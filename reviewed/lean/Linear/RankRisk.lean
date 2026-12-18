import Actual
import ScaleRank
open Finset
noncomputable section
namespace LinearCode.Law
variable {k r n : ℕ}
lemma noise_exists (hr : 1 ≤ r) (k : ℕ) : Nonempty (Noise k r) := by
  apply Fintype.card_pos_iff.mp
  by_contra! h
  have e := rank_count k r hr
  rw [show Fintype.card (Noise k r) = 0 by omega,mul_zero] at e
  exact Nat.not_le_of_lt (Fintype.card_pos (α:= Mat k r)) e

/-- All moments are computed as finite uniform averages. The zero input
row is deterministic and not used in the loss, moments, or parameter.
The estimate can be any function of the full n sample arrays. -/
theorem rank_risk (hk : 4 ≤ k) (hr : 2 ≤ r)
    (hn : 1 + (r*r+2)*n ≤ (k+r)*(k+r)) :
    Nonempty (Noise k r) ∧ ∃ t : ℝ, 0 < t ∧ t^2 * 2^r = dim k r - 2 ∧
      (∀ (a : Mat k r) u, u ∈ rows (Vec k r) → ∀ y, |target t a u y| ≤ 1/2) ∧
      (∀ (a : Mat k r) u, u ∈ rows (Vec k r) → ∀ y,
        (∑ b, obs t a b u y) / num (Noise k r) = target t a u y) ∧
      (∀ (a : Mat k r) (x : Array2 (Vec k r)),
        (∑ b, (∑ u ∈ rows (Vec k r), ∑ y, (obs t a b u y - target t a u y)*x u y)^2) /
          num (Noise k r) ≤ ∑ u ∈ rows (Vec k r), ∑ y, (x u y)^2) ∧
      (∀ est : (Fin n → Array2 (Vec k r)) → Array2 (Vec k r),
        ∃ a : Mat k r, (2:ℝ)^r / 64 ≤
          (∑ z : Fin n → Noise k r, loss (target t a) (est (fun i => obs t a (z i)))) /
            (num (Noise k r))^n) := by
  have hq : (4:ℝ) ≤ 2^r := by
    exact le_trans (show (4:ℝ) ≤ 2^2 by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
  have hd : 16*(2:ℝ)^r ≤ dim k r := by
    rw [dim,pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (show (16:ℝ) ≤ 2^4 by norm_num)
        (pow_le_pow_right₀ (by norm_num) hk)) (by positivity)
  have hd' : 2 < dim k r := by linarith
  letI := noise_exists (r:=r) (by omega) k
  obtain ⟨t,ht,hscale,hb,hub,hl⟩ := choose_scale _ _ hq hd
  refine ⟨inferInstance,t,ht,hscale,?_,obs_mean hd' t,obs_variance hd' t hscale,?_⟩
  · intro a u _ y
    have hp : 0 < 1/dim k r := by apply one_div_pos.mpr; linarith
    have hu : 1/dim k r ≤ 1 := (div_le_iff₀ (by linarith : 0 < dim k r)).mpr (by linarith)
    rw [target,entry,abs_mul, abs_of_pos (show 0 < t * delta (dim k r) (2^r) from hb)]
    exact le_trans (mul_le_of_le_one_right hb.le (by
      apply abs_le.mpr; split <;> constructor <;> linarith)) hub
  · intro est
    obtain ⟨a,ha⟩ := rank_experiment k r n (t * delta (dim k r) (2^r))
      (1/dim k r) t (by omega) hn est
    exact ⟨a,hl.trans ha⟩

#print axioms rank_risk
end LinearCode.Law
