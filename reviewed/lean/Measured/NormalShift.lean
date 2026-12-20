import NormalMoments
import Mathlib.MeasureTheory.Integral.Pi
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace LinearCode.Gauss.Shift
set_option maxHeartbeats 800000

def ell (a x : ℝ) := Real.exp (a*x - a^2/2)

lemma ell_pos (a x : ℝ) : 0 < ell a x := Real.exp_pos _

lemma ell_meas (a : ℝ) : Measurable (ell a) := by
  unfold ell
  fun_prop

lemma ell_integrable (a : ℝ) : Integrable (ell a) (gaussianReal 0 1) := by
  have h := integrable_of_mem_integrableExpSet (interior_subset (normal_interior a))
  have e : ell a = fun x : ℝ => Real.exp (a * id x) * (Real.exp (a^2/2))⁻¹ := by
    funext x
    rw [ell,Real.exp_sub,div_eq_mul_inv,id_eq]
  rw [e]
  exact h.mul_const _

lemma ell_mean (a : ℝ) : (∫ x, ell a x ∂gaussianReal 0 1) = 1 := by
  simp only [ell,Real.exp_sub,integral_div]
  have h := normal_mgf a
  simp only [mgf,id_eq] at h
  rw [h,div_self (Real.exp_pos _).ne']

lemma ell_add (a b x : ℝ) :
    ell a x * ell b x = Real.exp (a*b) * ell (a+b) x := by
  unfold ell
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

lemma ell_pair_integrable (a b : ℝ) :
    Integrable (fun x => ell a x * ell b x) (gaussianReal 0 1) := by
  simp only [ell_add]
  exact (ell_integrable (a+b)).const_mul _

theorem ell_pair (a b : ℝ) :
    (∫ x, ell a x * ell b x ∂gaussianReal 0 1) = Real.exp (a*b) := by
  simp only [ell_add,integral_const_mul,ell_mean,mul_one]

lemma density_eq (a x : ℝ) :
    gaussianPDFReal a 1 x = gaussianPDFReal 0 1 x * ell a x := by
  simp only [gaussianPDFReal,ell,NNReal.coe_one,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem law (a : ℝ) :
    gaussianReal a 1 =
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (ell a x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (ell_meas a).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply,gaussianPDF,density_eq,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

variable {I : Type} [Fintype I]
def L (D x : I → ℝ) : ℝ := ∏ i, ell (D i) (x i)

lemma pos (D x : I → ℝ) : 0 < L D x := prod_pos fun _ _ => ell_pos _ _

lemma meas (D : I → ℝ) : Measurable (L D) := by
  unfold L
  exact Finset.measurable_prod _ (fun i _ => (ell_meas _).comp (measurable_pi_apply _))

lemma prod_int (ν : I → Measure ℝ) [∀ i, SigmaFinite (ν i)] (f : I → ℝ → ℝ) :
    (∫ x, ∏ i, f i (x i) ∂(Measure.pi ν)) = ∏ i, ∫ x, f i x ∂(ν i) := by
  exact @integral_fintype_prod_eq_prod ℝ _ I _ (fun _ => ℝ) f
    (fun i => ⟨ν i⟩) (fun i => by change SigmaFinite (ν i);infer_instance)

lemma prod_integ (ν : I → Measure ℝ) [∀ i, SigmaFinite (ν i)] (f : I → ℝ → ℝ)
    (h : ∀ i, Integrable (f i) (ν i)) :
    Integrable (fun x => ∏ i, f i (x i)) (Measure.pi ν) := by
  exact @Integrable.fintype_prod_dep ℝ _ I _ (fun _ => ℝ) f
    (fun i => ⟨ν i⟩) (fun i => by change SigmaFinite (ν i);infer_instance) h

theorem pair (D H : I → ℝ) :
    (∫ x, L D x * L H x ∂(Measure.pi fun _ : I => gaussianReal 0 1)) =
    Real.exp (∑ i, D i * H i) := by
  simp only [L,← prod_mul_distrib]
  rw [prod_int _ (fun i x => ell (D i) x * ell (H i) x)]
  simp only [ell_pair,Real.exp_sum]

theorem pair_integrable (D H : I → ℝ) :
    Integrable (fun x => L D x * L H x) (Measure.pi fun _ : I => gaussianReal 0 1) := by
  simp only [L,← prod_mul_distrib]
  exact prod_integ _ (fun i x => ell (D i) x * ell (H i) x)
    (fun _ => ell_pair_integrable _ _)

#print axioms law
#print axioms pair
#print axioms pair_integrable
end LinearCode.Gauss.Shift