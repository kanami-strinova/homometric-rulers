import StatPair
import WishPair
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
noncomputable section
namespace PriorCheck.Stat

theorem pdf_iid {Ω : Type} [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)]
    (J : Type) [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (h : μ = volume.withDensity (fun z => ENNReal.ofReal (f z)))
    (hf : Integrable f) (p : ∀ z, 0 ≤ f z) :
    iid μ J = volume.withDensity (fun z => ENNReal.ofReal (∏ j, f (z j))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, _ ∂(Measure.pi (fun _ : J => (volume : Measure Ω))).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  let ν := fun j => (volume : Measure Ω).restrict (s j)
  have ok (j : J) : Integrable f (ν j) := hf.restrict
  have hp : Integrable (fun z => ∏ j, f (z j)) (Measure.pi ν) :=
    @Integrable.fintype_prod_dep ℝ _ J _ (fun _ => Ω) (fun _ => f)
      (fun j => ⟨ν j⟩) (fun j => by change SigmaFinite (ν j);infer_instance) ok
  have eq : (∫ z, ∏ j, f (z j) ∂Measure.pi ν) = ∏ j, ∫ x, f x ∂ν j :=
    @integral_fintype_prod_eq_prod ℝ _ J _ (fun _ => Ω) (fun _ => f)
      (fun j => ⟨ν j⟩) (fun j => by change SigmaFinite (ν j);infer_instance)
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ =>
    prod_nonneg fun _ _ => p _),eq,ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => integral_nonneg p)]
  apply prod_congr rfl
  intro i _
  rw [h,withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal (ok i)
    (ae_of_all _ p)]

abbrev half : ℝ≥0 := 1/2

theorem scaled_normal :
    MeasurePreserving (fun t : ℝ => t / Real.sqrt 2) (gaussianReal 0 1)
      (gaussianReal 0 half) := by
  refine ⟨by fun_prop,?_⟩
  have e : (fun t : ℝ => t / Real.sqrt 2) = ((Real.sqrt 2)⁻¹ * ·) :=
    by funext x; simp [div_eq_mul_inv,mul_comm]
  rw [e,gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  simp [half,inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

#print axioms pdf_iid
#print axioms scaled_normal
end PriorCheck.Stat