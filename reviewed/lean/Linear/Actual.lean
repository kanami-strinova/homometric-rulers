import CenterRank
open Finset
noncomputable section
namespace LinearCode.Law
variable {k r : ℕ}
def obs (t : ℝ) (a : Mat k r) (b : Noise k r) :=
  entry t (1 / dim k r) (act (a + b.val))
def target (t : ℝ) (a : Mat k r) :=
  entry (t * delta (dim k r) (2^r)) (1 / dim k r) (act a)

variable [Nonempty (Noise k r)]
lemma centered_obs (hd : 2 < dim k r) (t : ℝ) (a : Mat k r) (b : Noise k r)
    (u : Vec k r) (hu : u ∈ rows (Vec k r)) (y : Vec k r) :
    obs t a b u y - target t a u y =
      t * D (matrixLaw k r) b u (shift (act a u) y) := by
  have refl : 0 = shift (act a u) y ↔ act a u = y := by
    change 0 = y + act a u ↔ _
    rw [← doubleV (act a u),add_left_inj]
  have h := exact_mean hd (mem_erase.mp hu).1 (shift (act a u) y)
  simp only [refl] at h
  simp only [obs,target,entry,D,H,rearrange]
  linarith only [congrArg (fun s => t*s) h]

theorem obs_mean (hd : 2 < dim k r) (t : ℝ) (a : Mat k r)
    (u : Vec k r) (hu : u ∈ rows (Vec k r)) (y : Vec k r) :
    (∑ b, obs t a b u y) / num (Noise k r) = target t a u y := by
  have e := sum_congr (s₁:=univ) rfl
    (fun b _ => centered_obs hd t a b u hu y)
  simp only [D,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,
    sum_H, num] at e
  rw [div_eq_iff (numpos _).ne',mul_comm]
  unfold num
  linarith only [e]

theorem obs_variance (hd : 2 < dim k r) (t : ℝ) (ht : t^2 * 2^r = dim k r - 2)
    (a : Mat k r) (x : Array2 (Vec k r)) :
    (∑ b, (∑ u ∈ rows (Vec k r), ∑ y, (obs t a b u y - target t a u y)*x u y)^2) /
      num (Noise k r) ≤ ∑ u ∈ rows (Vec k r), ∑ y, (x u y)^2 := by
  let x' := fun u y => x u ((shift (act a u)).symm y)
  have term (b : Noise k r) : (∑ u ∈ rows (Vec k r), ∑ y,
      (obs t a b u y - target t a u y)*x u y) =
      t * ∑ u ∈ rows (Vec k r), ∑ y, D (matrixLaw k r) b u y * x' u y := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [←Equiv.sum_comp (shift (act a u)) (fun y => D (matrixLaw k r) b u y * x' u y)]
    simp only [x',Equiv.symm_apply_apply,centered_obs hd t a b u hu,mul_sum,mul_assoc]
  have energy (u : Vec k r) :
      RowCov.energy univ (x' u) = ∑ y, (x u y)^2 :=
    Equiv.sum_comp (shift (act a u)).symm (fun y => (x u y)^2)
  have hp : 1 < P (Vec k r) := by rw [row_count]; linarith
  have h := covariance_of_counts pair_rank hp (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (zero_count k r) (nonzero_count k r) x'
  rw [show P (Vec k r) - 1 = t^2 * 2^r by rw [ht,row_count];ring] at h
  simp only [energy] at h
  rw [div_le_iff₀ (numpos _)]
  simp only [term,mul_pow,←mul_sum]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^r)
  linarith only [h]

#print axioms obs_mean
#print axioms obs_variance
end LinearCode.Law
