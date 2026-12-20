import LocalTilt
open Finset Classical Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I]
variable {S : Ω → I → ℝ} {g : Ω → ℝ}
set_option maxHeartbeats 900000

def dot (a b : I → ℝ) := ∑ i, a i * b i

def LocalZero (μ : Measure Ω) (S : Ω → I → ℝ) (g : Ω → ℝ) :=
  ∀ᶠ θ : I → ℝ in 𝓝 0, Vanish μ (fun x => g x * Real.exp (dot θ (S x)))

lemma LocalZero.coord (l : LocalZero μ S g) (m : Measurable S) (i : I) :
    LocalZero μ S (fun x => g x * S x i) := by
  apply (eventually_eventually_nhds.mpr l).mono
  intro θ h
  let u (t : ℝ) := θ + t • (Pi.single i (1:ℝ) : I → ℝ)
  have cv : Tendsto u (𝓝 0) (𝓝 θ) := by
    have a : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
    simpa [u] using a.tendsto 0
  have d (t : ℝ) (x : Ω) : dot (u t) (S x) = dot θ (S x) + t * S x i := by
    simp [dot,u,Pi.single_apply,add_mul,sum_add_distrib,mul_ite,ite_mul]
  have hz : ∀ᶠ t : ℝ in 𝓝 0, Vanish μ
      (fun x => g x * Real.exp (dot θ (S x)) * Real.exp (t*S x i)) := by
    filter_upwards [cv.eventually h] with t ht
    simpa only [d,Real.exp_add,mul_assoc] using ht
  simpa only [mul_right_comm (g _) (Real.exp _)] using
    tilt_step ((measurable_pi_apply i).comp m) hz

lemma LocalZero.poly (m : Measurable S) {P : Fn I} (p : Poly P) (l : LocalZero μ S g) :
    LocalZero μ S (fun x => g x * P (S x)) := by
  induction p generalizing g with
  | const c =>
    apply l.mono
    intro θ h
    have e : (fun x => g x*c*Real.exp (dot θ (S x))) =
        fun x => g x*Real.exp (dot θ (S x))*c := by funext;ring
    rw [e]
    exact ⟨h.1.mul_const c, by rw [integral_mul_const,h.2,zero_mul]⟩
  | coord i => exact l.coord m i
  | @add A B _ _ a b =>
    filter_upwards [a l,b l] with θ h k
    simp only [mul_add,add_mul]
    exact ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2,zero_add]⟩
  | mul _ _ a b => simpa only [mul_assoc] using b (a l)

lemma LocalZero.base (l : LocalZero μ S g) : Vanish μ g := by
  simpa [dot] using l.self_of_nhds

/-- Completeness for polynomial functions of an arbitrary finite measurable
    statistic. No distribution or density of the statistic is needed. -/
theorem polynomial_complete (m : Measurable S) {P : Fn I} (p : Poly P)
    (h : LocalZero μ S (fun x => P (S x))) :
    ∀ (ν : Measure Ω), ν ≪ μ → ∀ᵐ x ∂ν, P (S x) = 0 := by
  intro ν ac
  have v := (h.poly m p).base
  have eq := (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) v.1).mp v.2
  apply ac.ae_le
  filter_upwards [eq] with x hx
  exact mul_self_eq_zero.mp hx

#print axioms LocalZero.poly
#print axioms polynomial_complete
end PriorCheck.Scatter