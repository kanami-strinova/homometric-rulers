import WishMap
import WishKernel

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

variable {R : Mx I}

lemma factor_cov (hA : A.PosDef) : ∃ S : Mx I, IsUnit S ∧ S * Sᴴ = A := by
  let S := hA.posSemidef.sqrt
  have hs : S * Sᴴ = A := by
    rw [show Sᴴ = S from hA.posSemidef.posSemidef_sqrt.1]
    exact hA.posSemidef.sqrt_mul_self
  refine ⟨S, (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr ?_),hs⟩
  intro he
  apply (det_posReal hA).ne'
  simp [← hs,det_mul,he]

omit [DecidableEq I] in
lemma matAct_comp {J : Type} (S T : Mx I) :
    (matAct S) ∘ (matAct T) = matAct (J:=J) (S * T) := by
  funext Z j
  exact mulVec_mulVec _ _ _

theorem law_cov_map (J : Type) [Fintype J] (hr : IsUnit R) (hA : A.PosDef) :
    (law J A).map (matAct R) = law J (R * A * Rᴴ) := by
  obtain ⟨S,hs,rfl⟩ := factor_cov hA
  rw [← law_map J hs,Measure.map_map (matAct_meas R) (matAct_meas S),
    matAct_comp,law_map J (hr.mul hs),conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma matAct_inv {J : Type} (hr : IsUnit R) (Z : J → I → ℂ) :
    matAct R⁻¹ (matAct R Z) = Z := by
  funext j
  simp only [matAct,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det R).mp hr),one_mulVec]

theorem whiten_map (J : Type) [Fintype J] (hr : IsUnit R) (hA : A.PosDef) :
    (law J (R * A * Rᴴ)).map (matAct R⁻¹) = law J A := by
  rw [← law_cov_map J hr hA,Measure.map_map (matAct_meas _) (matAct_meas _)]
  have he : matAct R⁻¹ ∘ matAct R = (id : (J → I → ℂ) → _) := funext (matAct_inv hr)
  rw [he,Measure.map_id]

theorem local_likelihood (J : Type) [Fintype J] (hr : IsUnit R) (hA : A.PosDef) :
    law J (R * A * Rᴴ) = (law J (R * Rᴴ)).withDensity
      (fun Z => ENNReal.ofReal (likelihood A (matAct R⁻¹ Z))) := by
  rw [← law_cov_map J hr hA, ← law_map J hr,change_law J A]
  ext s hs
  rw [Measure.map_apply (matAct_meas R) hs,withDensity_apply _ (matAct_meas R hs),
    withDensity_apply _ hs, setLIntegral_map (f:=fun Z => ENNReal.ofReal (likelihood A (matAct R⁻¹ Z))) hs
      ((likelihood_meas A).comp (matAct_meas R⁻¹)).ennreal_ofReal (matAct_meas R)]
  simp only [matAct_inv hr]

theorem local_gram (J : Type) [Fintype J] (hr : IsUnit R) (hA : A.PosDef)
    (hB : B.PosDef) (hP : (prec A B).PosDef) :
    (∫ Z, likelihood A (matAct R⁻¹ Z) * likelihood B (matAct R⁻¹ Z) ∂law J (R * Rᴴ)) =
      (1 - (A - 1) * (B - 1)).det.re⁻¹ ^ Fintype.card J := by
  rw [← law_map J hr,integral_map (matAct_meas R).aemeasurable]
  · simp only [matAct_inv hr]
    exact gram J hA hB hP
  · exact (((likelihood_meas A).comp (matAct_meas R⁻¹)).mul
      ((likelihood_meas B).comp (matAct_meas R⁻¹))).aestronglyMeasurable

theorem law_ac (J : Type) [Fintype J] (A : Mx I) : law J A ≪ law J 1 := by
  rw [change_law J A]
  exact withDensity_absolutelyContinuous _ _

#print axioms local_gram
#print axioms law_cov_map
#print axioms whiten_map
#print axioms local_likelihood
end PriorCheck.Wish