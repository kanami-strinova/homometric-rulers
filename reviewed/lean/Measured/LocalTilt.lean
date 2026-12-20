import NormalCentered
open Finset Classical Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PriorCheck.Scatter
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 900000

def Vanish (μ : Measure Ω) (g : Ω → ℝ) : Prop :=
  Integrable g μ ∧ (∫ x, g x ∂μ) = 0

lemma envelope {a t : ℝ} (ha : 0 < a) (ht : |t| < a) (b z : ℝ) :
    ‖b * Real.exp (t*z) * z‖ ≤
      a⁻¹ * (|b * Real.exp (2*a*z)| + |b * Real.exp (-(2*a)*z)|) := by
  have v : t*z ≤ a*|z| := by
    exact (le_abs_self _).trans ((abs_mul t z).le.trans
      (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)))
  have e : Real.exp (t*z) * (a*|z|) ≤ Real.exp (2*a*z) + Real.exp (-(2*a)*z) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show a*|z| ≤ Real.exp (a*|z|) by linarith [Real.add_one_le_exp (a*|z|)])
        (Real.exp_pos _).le)
    rw [← Real.exp_add]
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h] at v ⊢
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_nonpos h] at v ⊢
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [le_inv_mul_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left e (abs_nonneg b)]

/-- Local integrability of the exponential tilts suffices. There is no
    assumption on the distribution of z, or on derivative moments. -/
lemma tilt_step {b z : Ω → ℝ} (mz : Measurable z)
    (loc : ∀ᶠ t : ℝ in 𝓝 0, Vanish μ (fun x => b x * Real.exp (t*z x))) :
    Vanish μ (fun x => b x * z x) := by
  let F := fun (t : ℝ) x => b x * Real.exp (t*z x)
  let D := fun (t : ℝ) x => F t x * z x
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp loc
  let a := δ/3
  have ha : 0 < a := by unfold a; positivity
  have left : Integrable (F (-(2*a))) μ := (h (y:= -(2*a)) (by
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by positivity)];unfold a;linarith)).1
  have right : Integrable (F (2*a)) μ := (h (y:=2*a) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)];unfold a;linarith)).1
  have base : Integrable (F 0) μ := loc.self_of_nhds.1
  have md : AEStronglyMeasurable (D 0) μ := base.aestronglyMeasurable.mul mz.aestronglyMeasurable
  have der (x : Ω) (t : ℝ) : HasDerivAt (fun u => F u x) (D t x) t := by
    simpa [F,D,mul_assoc] using ((((hasDerivAt_id' t).mul_const (z x)).exp).const_mul (b x))
  obtain ⟨ok,df⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=D) (x₀:=0) ha
    (loc.mono (fun _ v => v.1.aestronglyMeasurable)) base md
    (ae_of_all _ (fun x t ht => envelope ha (by
      simpa [Metric.mem_ball,Real.dist_eq] using ht : |t| < a) (b x) (z x)))
    ((right.abs.add left.abs).const_mul a⁻¹) (ae_of_all _ (fun x t _ => der x t))
  have eq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] (fun t => ∫ x, F t x ∂μ) :=
    loc.mono (fun _ v => v.2.symm)
  have z0 := (df.congr_of_eventuallyEq eq).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have v : Vanish μ (D 0) := ⟨ok,z0⟩
  simpa [D,F] using v

#print axioms tilt_step
end PriorCheck.Scatter