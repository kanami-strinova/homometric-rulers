import GaussianExpectation
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic

/- Moment identities of the concrete probability measure gaussianReal 0 1.
   The differential equation for the MGF propagates to all tilted moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace LinearCode.Gauss

theorem normal_mgf (t : ℝ) :
    mgf id (gaussianReal 0 1) t = Real.exp (t^2/2) := by
  simpa using mgf_gaussianReal (μ := 0) (v := 1) (p := gaussianReal 0 1)
    (X := id) Measure.map_id t

theorem normal_interior (t : ℝ) :
    t ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
  have h : integrableExpSet id (gaussianReal 0 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    exact (mgf_pos_iff (X := id) (μ := gaussianReal 0 1) (t := s)).mp
      (by rw [normal_mgf]; exact Real.exp_pos _)
  rw [h, interior_univ]
  exact Set.mem_univ _

theorem normal_integrable (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (normal_interior 0) k

def normalTilt (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * Real.exp (t*x) ∂(gaussianReal 0 1)

theorem normalTilt_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (normalTilt k) (normalTilt (k+1) t) t :=
  hasDerivAt_integral_pow_mul_exp_real (normal_interior t) k

theorem normalTilt_zero (t : ℝ) : normalTilt 0 t = Real.exp (t^2/2) := by
  simpa [normalTilt,mgf] using normal_mgf t

theorem normalTilt_recurrence (k : ℕ) (t : ℝ) :
    normalTilt (k+1) t = t * normalTilt k t + k * normalTilt (k-1) t := by
  induction k generalizing t with
  | zero =>
    have h := normalTilt_deriv 0 t
    rw [show normalTilt 0 = fun u => Real.exp (u^2/2) from funext normalTilt_zero] at h
    have eq := h.unique (((hasDerivAt_pow 2 t).div_const 2).exp)
    rw [eq,normalTilt_zero]
    norm_num
    ring
  | succ k ih =>
    have h := normalTilt_deriv (k+1) t
    rw [show normalTilt (k+1) =
        fun u => u * normalTilt k u + k * normalTilt (k-1) u from funext ih] at h
    have eq := h.unique (((hasDerivAt_id' t).mul (normalTilt_deriv k t)).add
      ((normalTilt_deriv (k-1) t).const_mul (k:ℝ)))
    rw [eq,Nat.add_sub_cancel,Nat.cast_succ]
    cases k with
    | zero => simp [add_comm]
    | succ k =>
      rw [Nat.add_sub_cancel]
      ring

theorem normalTilt_at_zero (k : ℕ) : normalTilt k 0 = scalar k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [normalTilt_zero,scalar]
    | 1 => simpa [scalar] using normalTilt_recurrence 0 0
    | k+2 =>
      rw [normalTilt_recurrence (k+1),Nat.add_sub_cancel,ih k (by omega),scalar]
      simp

theorem normal_moment (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) = scalar k := by
  simpa [normalTilt] using normalTilt_at_zero k

#print axioms normal_mgf
#print axioms normal_integrable
#print axioms normalTilt_recurrence
#print axioms normal_moment
end LinearCode.Gauss