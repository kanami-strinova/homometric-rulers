import RankCount
open Finset
noncomputable section
namespace LinearCode

/-- Actual distribution: the n matrices in z are independent and uniform
among all binary matrices with nullity r. The row indexed by 0 is ignored
in the loss; it is deterministic even if revealed to the estimator. -/
theorem rank_experiment (k r n : ℕ) (b c t : ℝ)
    (hr : 1 ≤ r) (hn : 1 + (r*r+2)*n ≤ (k+r)*(k+r))
    (est : (Fin n → Array2 (Vec k r)) → Array2 (Vec k r)) :
    ∃ a : Mat k r, (2:ℝ)^(k+r)*b^2/8 ≤
      (∑ z : Fin n → Noise k r, loss (entry b c (act a))
        (est (fun i => entry t c (act (a + (z i).val))))) /
        (Fintype.card (Noise k r):ℝ)^n := by
  have hk := rank_count k r hr
  have kn : 0 < Fintype.card (Noise k r) := by
    by_contra! he
    have h0 : Fintype.card (Noise k r) = 0 := by omega
    rw [h0,mul_zero] at hk
    exact Nat.not_le_of_lt (Fintype.card_pos (α:= Mat k r)) hk
  letI := Fintype.card_pos_iff.mp kn
  have h' : Fintype.card (Mat k r) ≤ 2^(r*r+2)*Fintype.card (Noise k r) :=
    hk.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨a,ha⟩ := finite_lower n (k+r) r b c act additive faithful
    (fun z : Noise k r => z.val) Subtype.val_injective
    (fun x => entry t c (act x)) est (size_mat k r) h' hn
  rw [sizeVec,Nat.cast_pow,Nat.cast_ofNat] at ha
  exact ⟨a,ha⟩

#print axioms rank_experiment
end LinearCode
