import WishWhiten

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

variable {R : Mx I} {J : Type} [Fintype J]

theorem law_ac_cov (J : Type) [Fintype J] (A : Mx I) (hB : B.PosDef) :
    law J A ≪ law J B := by
  exact (withDensity_absolutelyContinuous volume _).trans
    (withDensity_absolutelyContinuous' (joint_meas B).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun Z => (ENNReal.ofReal_pos.mpr (joint_pos hB Z)).ne'))

lemma likelihood_pos (hA : A.PosDef) (Z : J → I → ℂ) :
    0 < likelihood A Z := by
  rw [likelihood_exp]
  have ha := det_posReal hA
  positivity

theorem local_response (hr : IsUnit R) (hA : A.PosDef) (f : (J → I → ℂ) → ℝ) :
    (∫ Z, f Z ∂law J (R * A * Rᴴ)) =
      ∫ Z, likelihood A (matAct R⁻¹ Z) * f Z ∂law J (R * Rᴴ) := by
  have hm : Measurable (fun Z : J → I → ℂ => likelihood A (matAct R⁻¹ Z)) :=
    (likelihood_meas A).comp (matAct_meas R⁻¹)
  rw [local_likelihood J hr hA, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (likelihood_pos hA _).le,smul_eq_mul]

theorem local_square_integrable (J : Type) [Fintype J] (hr : IsUnit R) (hA : A.PosDef)
    (hP : (prec A A).PosDef) :
    Integrable (fun Z => likelihood A (matAct R⁻¹ Z) ^ 2) (law J (R * Rᴴ)) := by
  simp only [sq]
  by_contra hf
  have hp := (Complex.pos_iff.mp (gram_det hA hA hP)).1
  exact (pow_pos (inv_pos.mpr hp) (Fintype.card J)).ne'
    ((local_gram J hr hA hA hP).symm.trans (integral_undef hf))

theorem local_response_integrable (hr : IsUnit R) (hA : A.PosDef)
    (hP : (prec A A).PosDef) {f : (J → I → ℂ) → ℝ}
    (hm : Measurable f) (hf : Integrable (fun Z => f Z ^ 2) (law J (R * Rᴴ))) :
    Integrable (fun Z => likelihood A (matAct R⁻¹ Z) * f Z) (law J (R * Rᴴ)) := by
  refine ((local_square_integrable J hr hA hP).add hf).mono'
    (((likelihood_meas A).comp (matAct_meas R⁻¹)).mul hm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun Z => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs]
  generalize likelihood A (matAct R⁻¹ Z) = x
  generalize f Z = y
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x + y)],by nlinarith [sq_nonneg (x - y)]⟩

omit [DecidableEq I] in
theorem scatter_map (R : Mx I) (Z : J → I → ℂ) :
    scatter (matAct R Z) = R * scatter Z * Rᴴ := by
  have hc : columns (matAct R Z) = R * columns Z := by
    ext i j
    rfl
  simp only [scatter,hc,conjTranspose_mul,Matrix.mul_assoc]

#print axioms law_ac_cov
#print axioms local_response
#print axioms local_response_integrable
#print axioms scatter_map
end PriorCheck.Wish