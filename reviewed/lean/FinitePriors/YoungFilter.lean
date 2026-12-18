import YoungWidth
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b d : ℕ}

/-!
Paths may be encoded by rows or columns. Both encodings use one step
per added box. The proof below computes precisely the scalar multiplier
on a final shape for either encoding. It uses neither a hypothesized
tower property nor a formula for a determinant of skew shape counts.

The growth-word convention for standard tableaux is used throughout.
This module does not identify representation-theoretic branching with
these paths or estimate the tensor norm of a translated polynomial.
-/

lemma width_test (m : ℕ) (lam : Fin b → ℕ) (fits : ∀ i, lam i ≤ d) :
    (∀ j : Fin d, m ≤ j.val → conjugate d lam j = 0) ↔ (∀ i, lam i ≤ m) := by
  constructor
  · intro h i
    by_contra! big
    let j : Fin d := ⟨m,lt_of_lt_of_le big (fits i)⟩
    have p : 0 < conjugate d lam j := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,big⟩⟩
    exact p.ne' (h j le_rfl)
  · intro h j hj
    unfold conjugate
    by_contra bad
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    exact not_le.mpr (mem_filter.mp hi).2 ((h i).trans hj)

theorem width_filter (m : ℕ) (lam : Fin b → ℕ) (fits : ∀ i, lam i ≤ d) :
    let k := area lam
    let a := state (conjugate d lam)
    (∑ h ∈ range (k+1), (k.choose h : ℝ) *
      (run grow (fun y => count h y * coeffRow m h y) (k-h) a /
        count k a)) =
      if ∀ i, lam i ≤ m then 1 else 0 := by
  have t := filter m _ (conjugate_mono d lam)
  simp only [area_conj lam fits,width_test m lam fits] at t
  exact t

/-- Joint estimates needed after the scalar projection: both cutoffs,
    both coefficient bounds, support, and the subtableau growth bound. -/
theorem both_cutoffs {I : Type} [Fintype I] {n k j l : ℕ}
    (lam : Fin b → ℕ) (mono : Antitone lam) (fits : ∀ i, lam i ≤ d)
    (rows : I → Fin b) (cols : I → ℕ) (cells : ∀ t, cols t < lam (rows t))
    (hm : n/32 ≤ b) (hd : n/32 ≤ d) (pos : 0 < area lam)
    (hj : j ≤ area lam) (hk : area lam ≤ k)
    {z : ℝ} (choice : z = cRow (n/32) lam ∨ z = cWidth d (n/32) lam)
    (nz : z ≠ 0) :
    |z * (area lam).choose j * k.choose (area lam)| ≤ 8^k ∧
    side lam * (n/32 + side lam) ≤ area lam ∧
    n * side lam ≤ 32 * k ∧ n/32 < area lam ∧
    (tableaux (fun i => (rows i).val) cols l).card ≤ (2 * side lam)^l := by
  have support : side lam * (n/32 + side lam) ≤ area lam := by
    rcases choice with rfl|rfl
    · exact durfee_paths lam mono hm nz
    · exact durfee_width lam mono fits hd nz
  have hs := side_positive lam mono pos
  have le : n / 32 + side lam ≤ area lam :=
    (Nat.le_mul_of_pos_left _ hs).trans support
  refine ⟨?_,support,?_,by omega,standard_bound lam mono rows cols cells l⟩
  · rcases choice with rfl|rfl
    · exact coeff_factor _ hj hk
    · have ar := area_conj lam fits
      have e := coeff_factor (m := n/32) (conjugate d lam)
        (r := j) (k := k) (by omega) (by omega)
      rw [ar] at e
      exact e
  · calc
      _ ≤ (32 * (n/32 + side lam)) * side lam := Nat.mul_le_mul_right _ (by omega)
      _ = 32 * (side lam * (n / 32 + side lam)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (support.trans hk)

end PriorCheck.Walk
#print axioms PriorCheck.Walk.both_cutoffs
#print axioms PriorCheck.Walk.width_filter
#print axioms PriorCheck.Walk.high_support
