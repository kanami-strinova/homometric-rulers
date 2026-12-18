import Barrier
import Contrast
import Maximum
import TwoSided
open Finset Lower Joint.Runs DirectPair SectionsMA
noncomputable section
namespace MAExtra
variable {S A B : Finset ℤ} {d : ℕ} {δ s Q : ℝ} {K : ℤ → ℤ → ℝ} {u v : ℕ → ℝ}

theorem kernel_max (sp : 0 < s) (sq : s^2 = δ) (hu : δ ≤ 1)
    (inv : Gaussian.Inv S δ K) : ∀ x ∈ S, ∀ y ∈ S, s*K x y ≤ 2 := by
  intro x hx y hy
  have hp : 0 < δ := sq ▸ sq_pos_of_ne_zero sp.ne'
  let g := fun i : ℤ => 2 * (1-s/2)^((i-y).natAbs)
  have bound : s*K x y ≤ g x := by
    apply comparison hp hu (fun i => s*K i y) g _ x hx
    intro z hz
    apply le_trans _ (super sp sq hu y z hz)
    simp only [mul_left_comm (maCov δ z _) s,←mul_sum,inv z hz y hy]
    split <;> simp
  apply bound.trans
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by nlinarith) (by linarith))

theorem saturated (sp : 0 < s) (sq : s^2 = δ) (hu : δ ≤ 1)
    (ok : Valid A B d Q) (ai : Information A d δ u) (bi : Information B d δ v) :
    δ*s*total d u ≤ 32*total d v := by
  have hp : 0 < δ := sq ▸ sq_pos_of_ne_zero sp.ne'
  have au := attained_of_info hp.le hu ok.endA ai
  have av := attained_of_info hp.le hu ok.endB bi
  obtain ⟨K,_,inv,_⟩ := bi
  unfold total
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hl := mem_range.mp hh
  have j := contrast_lower hp.le hu sp inv (av h hl)
    (kernel_pos hp hu inv) (kernel_max sp sq hu inv) (kernel_sum hp hu inv)
  have m : 0 < (bin A h).card := by rw [bin_card]; exact ok.completeA h hl
  have z := trivial_bound A hp.le hu (au h hl) m
  rw [bin_card,←ok.equal,←bin_card] at j
  have e : δ*s*u h ≤ 32*v h := by
    linarith only [mul_le_mul_of_nonneg_left z (optimal_pos hp.le hu (av h hl)).le,
      mul_le_mul_of_nonneg_right j (optimal_pos hp.le hu (au h hl)).le]
  linarith only [mul_le_mul_of_nonneg_left e (w_bounds hl).1.le]

#print axioms kernel_max
#print axioms saturated
end MAExtra
