import Rigidity
open Finset
noncomputable section
namespace SRGAudit
variable {X L : Type} [Fintype X] [DecidableEq X] [AddCommGroup L]

/-- Reachable from a via off-diagonal edges, by induction over closed sets. -/
def reach (P : X → X → ℕ) (a z : X) :=
  ∀ U : X → Prop, U a → (∀ x y, U x → x ≠ y → P x y = 1 → U y) → U z

/-- Certificate required only for connected, loopless supports. -/
def UniqueConnected (π : X → X → L) (a b : X) (B : X → X → ℕ) (k : ℕ) :=
  ∀ (T : Finset X) (Q : X → X → ℕ), T.card ≤ k →
   (∀ x y, Q x y = Q y x) → (∀ x y, Q x y < 2) → (∀ x, Q x x = 0) →
   (∀ x y, x ∉ T → Q x y = 0) → (∀ x ∈ T, reach Q a x) →
   (∀ x, (∑ y, Q x y • π x y) = 0) →
   Q a b = 1 → T.card = k ∧ Q = B

theorem isolate_component {π : X → X → L} {a b : X} {B : X → X → ℕ} {k : ℕ}
    (ab : a ≠ b) (diag : ∀ x, π x x = 0) (iso : UniqueConnected π a b B k) :
    Locked π a b B k := by
  classical
  intro S P size sym small out ok hit
  have ha : a ∈ S := by
    by_contra h
    have z := out a b h
    omega
  have ra : reach P a a := fun _ start _ => start
  have step : ∀ x y, reach P a x → x ≠ y → P x y = 1 → reach P a y :=
    fun x y hx hxy he U hU hc => hc x y (hx U hU hc) hxy he
  let T := univ.filter (reach P a)
  have tin (x : X) : x ∈ T ↔ reach P a x := by simp [T]
  have sub : T ⊆ S := by
    intro x hx
    apply (tin x).mp hx (fun y => y ∈ S) ha
    intro u v _ _ e
    by_contra hn
    have hz := (sym u v).trans (out v u hn)
    omega
  let Q := fun x y => if x ∈ T ∧ x ≠ y then P x y else 0
  have edge : ∀ x y, Q x y = 1 → Q y x = 1 := by
    intro x y h
    unfold Q at h
    split at h
    · next hm =>
        have hy := (tin y).mpr (step x y ((tin x).mp hm.1) hm.2 h)
        simpa only [Q,if_pos (And.intro hy (Ne.symm hm.2)), ← sym x y] using h
    · omega
  have qsmall (x y : X) : Q x y < 2 := by
    unfold Q
    split
    · exact small x y
    · decide
  have qsym (x y : X) : Q x y = Q y x := by
    have := edge x y
    have := edge y x
    have := qsmall x y
    have := qsmall y x
    omega
  have qout (x y : X) (h : x ∉ T) : Q x y = 0 := by simp [Q,h]
  have connected (x : X) (hx : x ∈ T) : reach Q a x := by
    intro U start closed
    have aux : reach P a x ∧ U x := by
      apply (tin x).mp hx (fun z => reach P a z ∧ U z) ⟨ra,start⟩
      intro u v hu ne h
      exact ⟨step u v hu.1 ne h, closed u v hu.2 ne
        (by simp [Q,(tin u).mpr hu.1,ne,h])⟩
    exact aux.2
  have qok (x : X) : (∑ y, Q x y • π x y) = 0 := by
    by_cases h : x ∈ T
    · refine Eq.trans ?_ (ok x)
      apply sum_congr rfl
      intro y _
      by_cases hxy : x = y
      · subst y; simp [diag, nsmul_zero]
      · simp [Q,h,hxy]
    · simp [Q,h,zero_nsmul]
  have qhit : Q a b = 1 := by simp [Q,(tin a).mpr ra,ab,hit]
  obtain ⟨nt,eq⟩ := iso T Q ((card_le_card sub).trans size) qsym qsmall
     (by intro x; simp [Q]) qout connected qok qhit
  have same : T = S := eq_of_subset_of_card_le sub (by omega)
  refine ⟨same ▸ nt, ?_⟩
  intro x y ne
  rw [← eq]
  by_cases h : x ∈ T
  · simp [Q,h,ne]
  · rw [qout x y h, out x y (same ▸ h)]

end SRGAudit
