import StatPDF
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
noncomputable section
namespace PriorCheck.Stat
def phi (z : ℂ) : ℝ := π⁻¹ * Wish.scalarWeight z

lemma phi_pdf (t : Fin 2 → ℝ) :
    (∏ j, gaussianPDFReal 0 half (t j)) = phi (Complex.measurableEquivPi.symm t) := by
  rw [Fin.prod_univ_two]
  simp only [gaussianPDFReal,show 2 * π * (half:ℝ) = π by simp [half];ring,
    show 2 * (half:ℝ) = 1 by norm_num [half]]
  simp [phi,Wish.scalarWeight,Complex.normSq_apply]
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 1
  · rw [← mul_inv,Real.mul_self_sqrt Real.pi_pos.le]
  · congr 1;ring

def cScalar : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (phi z))

theorem scalar_iso :
    MeasurePreserving Complex.measurableEquivPi.symm (iid (gaussianReal 0 half) (Fin 2))
      cScalar := by
  have h := Complex.volume_preserving_equiv_pi.symm
  refine ⟨h.measurable,?_⟩
  have g : gaussianReal 0 half = volume.withDensity
      (fun z => ENNReal.ofReal (gaussianPDFReal 0 half z)) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num [half])
  rw [pdf_iid (Fin 2) _ _ g (integrable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _)]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),cScalar,
    withDensity_apply _ hs,←lintegral_indicator (h.measurable hs),←lintegral_indicator hs,
    ← h.lintegral_comp_emb Complex.measurableEquivPi.symm.measurableEmbedding]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,phi_pdf]
  rfl

instance scalar_prob : IsProbabilityMeasure cScalar := by
  rw [←scalar_iso.map_eq]
  exact isProbabilityMeasure_map scalar_iso.measurable.aemeasurable

#print axioms scalar_iso
end PriorCheck.Stat