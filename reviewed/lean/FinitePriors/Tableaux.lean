import Durfee
open Finset Classical
noncomputable section
namespace PriorCheck

variable {b : ℕ}

lemma covers (lam : Fin b → ℕ) (mono : Antitone lam) (i : Fin b) (j : ℕ)
    (box : j < lam i) : i.val < side lam ∨ j < side lam := by
  by_contra! no
  let r := side lam
  let first : Fin (r+1) → Fin b := fun t => ⟨t.val,by omega⟩
  have inj : Function.Injective first := fun u v e => Fin.ext (show (first u).val = (first v).val from congrArg Fin.val e)
  have sub : univ.image first ⊆ above lam := by
    intro a h
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    have le : first t ≤ i := show t.val ≤ i.val by omega
    have m := mono le
    have val : (first t).val = t.val := rfl
    exact mem_filter.mpr ⟨mem_univ _, by unfold A; omega⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bound
  exact (Nat.not_succ_le_self r) bound

variable {I : Type} [Fintype I] {l : ℕ}

/-- At entry i+1, the cell is t i. Sorting the labels in the same
    row or the same column gives the standard-tableau condition. -/
def standard (row col : I → ℕ) (t : Fin l → I) :=
  Function.Bijective t ∧ ∀ i j : Fin l, i < j →
    (row (t i) = row (t j) → col (t i) < col (t j)) ∧
    (col (t i) = col (t j) → row (t i) < row (t j))

def tableaux (row col : I → ℕ) (l : ℕ) :=
  univ.filter (standard (l := l) row col)

omit [Fintype I] in
lemma decode {J : Type} (part : I → J) (weight : I → ℕ)
    (s t : Fin l → I) (ss : Function.Surjective s) (ts : Function.Surjective t)
    (so : ∀ i j, i < j → part (s i) = part (s j) → weight (s i) < weight (s j))
    (to' : ∀ i j, i < j → part (t i) = part (t j) → weight (t i) < weight (t j))
    (same : part ∘ s = part ∘ t) : s = t := by
  by_contra neq
  let bad := univ.filter fun i => s i ≠ t i
  have ne : bad.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp neq
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := bad.min' ne
  have hi : s i ≠ t i := (mem_filter.mp (bad.min'_mem ne)).2
  have first (j : Fin l) (hj : j < i) : s j = t j := by
    by_contra h
    exact (not_le_of_gt hj) (bad.min'_le j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have eq : part (s i) = part (t i) := congrFun same i
  obtain ⟨j, hj⟩ := ss (t i)
  obtain ⟨k, hk⟩ := ts (s i)
  have hj' : i < j := by
    rcases lt_trichotomy i j with h|h|h
    · exact h
    · subst j; contradiction
    · have v := to' j i h (by rw [←first j h,hj])
      rw [←first j h,hj] at v; omega
  have hk' : i < k := by
    rcases lt_trichotomy i k with h|h|h
    · exact h
    · subst k;exact False.elim (hi hk.symm)
    · have v := so k i h (by rw [first k h,hk])
      rw [first k h,hk] at v; omega
  have p := so i j hj' (by rw [hj,eq])
  have q := to' i k hk' (by rw [hk,eq])
  rw [hj] at p
  rw [hk] at q
  omega

/-- Any subdiagram of lambda, of size l, has at most (2r)^l
    standard tableaux, where r is the Durfee side of lambda. -/
theorem standard_bound (lam : Fin b → ℕ) (mono : Antitone lam)
    (row : I → Fin b) (col : I → ℕ) (box : ∀ x, col x < lam (row x)) (l : ℕ) :
    (tableaux (fun x => (row x).val) col l).card ≤ (2 * side lam)^l := by
  let r := side lam
  let R := fun x => (row x).val
  let part : I → Fin (2*r) := fun x =>
    ⟨if R x < r then R x else r + col x, by
      have h : R x < r ∨ col x < r := covers lam mono _ _ (box x)
      split <;> omega⟩
  let w : I → ℕ := fun x => R x + col x
  have same (x y : I) (h : part x = part y) : R x = R y ∨ col x = col y := by
    have p := congrArg Fin.val h
    change (if R x < r then R x else r + col x) = (if R y < r then R y else r + col y) at p
    split_ifs at p <;> omega
  have ord (s : Fin l → I) (hs : s ∈ tableaux R col l)
      (i j : Fin l) (lt : i < j) (h : part (s i) = part (s j)) : w (s i) < w (s j) := by
    have a := (mem_filter.mp hs).2.2 i j lt
    unfold w
    rcases same _ _ h with h|h
    · have := a.1 h;omega
    · have := a.2 h;omega
  have bound : (tableaux R col l).card ≤ (univ : Finset (Fin l → Fin (2*r))).card := by
    apply card_le_card_of_injOn (fun s => part ∘ s) (fun _ _ => mem_univ _)
    intro s hs t ht h
    exact decode part w s t (mem_filter.mp hs).2.1.2 (mem_filter.mp ht).2.1.2
      (ord s hs) (ord t ht) h
  simpa [Fintype.card_fun,r,R] using bound

end PriorCheck

