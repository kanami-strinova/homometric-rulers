import YoungPrefix
import Tableaux
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

def state (lam : Fin b → ℕ) : State b := fun i => (A lam i : ℤ)

lemma state_add (lam : Fin b → ℕ) (i : Fin b) :
    state lam i = start b i + lam i := by unfold state A start;omega

lemma state_strict (lam : Fin b → ℕ) (mono : Antitone lam) : StrictAnti (state lam) := by
  intro i j h
  have t := mono h.le
  rw [state_add,state_add]
  unfold start
  omega

/-- The normalized row-cut coefficient of a Young shape. The counting
    convention is a chain of one-box extensions, i.e. a growth word. -/
def cRow (m : ℕ) (lam : Fin b → ℕ) := coeffRow m (area lam) (state lam)

/-- Durfee support directly from growth counts. The intermediate
    particle cancellation does not require determinant identities. -/
theorem durfee_paths (lam : Fin b → ℕ) (mono : Antitone lam)
    {m : ℕ} (hm : m ≤ b) (nz : cRow m lam ≠ 0) :
    side lam * (m + side lam) ≤ area lam := by
  have support := high_support m (area lam) _ (state_strict lam mono) nz
  let k : Fin m → Fin b := fun j => ⟨b-m+j.val, by omega⟩
  have p (j : Fin m) : ∃ i, A lam i = b-m+j.val := by
    obtain ⟨i,hi⟩ := support (k j) (Nat.le_add_right _ _)
    exact ⟨i,Int.ofNat_inj.mp hi⟩
  choose f hf using p
  have inj : Function.Injective f := by
    intro i j e
    have hi := hf i
    rw [e,hf j] at hi
    omega
  let T := univ.image f
  have hd : Disjoint (above lam) T := by
    refine disjoint_left.mpr ?_
    intro i hi ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have l := (mem_filter.mp hi).2
    rw [hf] at l
    omega
  apply area_lower lam mono (above lam ∪ T) m
  · rw [card_union_of_disjoint hd,show T.card = m by
      rw [show T = univ.image f by rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]]
    rfl
  · intro i hi
    rcases mem_union.mp hi with l|r
    · exact (Nat.sub_le _ _).trans (mem_filter.mp l).2
    · obtain ⟨j,_,rfl⟩ := mem_image.mp r
      rw [hf]
      exact Nat.le_add_right _ _

theorem shape_factor {I : Type} [Fintype I] {n k l : ℕ}
    (lam : Fin b → ℕ) (mono : Antitone lam) (hm : n/32 ≤ b)
    (nz : cRow (n/32) lam ≠ 0) (pos : 0 < area lam) (hk : area lam ≤ k)
    (rows : I → Fin b) (cols : I → ℕ) (cells : ∀ t, cols t < lam (rows t)) :
    n * side lam ≤ 32 * k ∧ n/32 < area lam ∧
    (tableaux (fun i => (rows i).val) cols l).card ≤ (2 * side lam)^l := by
  have d := durfee_paths lam mono hm nz
  have hs := side_positive lam mono pos
  have le : n / 32 + side lam ≤ area lam :=
    (Nat.le_mul_of_pos_left _ hs).trans d
  refine ⟨?_,by omega,standard_bound lam mono rows cols cells l⟩
  calc
    _ ≤ (32 * (n/32 + side lam)) * side lam := Nat.mul_le_mul_right _ (by omega)
    _ = 32 * (side lam * (n / 32 + side lam)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (d.trans hk)

end PriorCheck.Walk
#print axioms PriorCheck.Walk.durfee_paths
#print axioms PriorCheck.Walk.shape_factor
