import WishIID

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

variable {R : Mx I}

lemma cov_pos (hr : IsUnit R) : (R * Rᴴ).PosDef := by
  simpa only [mul_one] using (PosDef.one (n:=I) (R:=ℂ)).mul_mul_conjTranspose_same
    (B:=R) (vecMul_injective_iff_isUnit.mpr hr)

lemma whiten_quad (hr : IsUnit R) (x : I → ℂ) :
    quad (R * Rᴴ)⁻¹ (R *ᵥ x) = quad 1 x := by
  have h := Matrix.nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hr)
  have hh : Rᴴ * Rᴴ⁻¹ = 1 := by
    rw [← conjTranspose_nonsing_inv,← conjTranspose_mul,h,conjTranspose_one]
  unfold quad
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_inv_rev]
  rw [Matrix.mul_assoc Rᴴ,Matrix.mul_assoc Rᴴ⁻¹,h,mul_one,hh]

lemma cov_jac (R : Mx I) :
    LinearMap.det ((Matrix.toLin' R).restrictScalars ℝ) = (R * Rᴴ).det.re := by
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,LinearMap.det_toLin',
      det_square,det_mul,det_mul R,mul_comm]

theorem oneLaw_map (hr : IsUnit R) :
    (oneLaw 1).map (fun x => R *ᵥ x) = oneLaw (R * Rᴴ) := by
  let A := R * Rᴴ
  let T := (Matrix.toLin' R).restrictScalars ℝ
  have ht : LinearMap.det T = A.det.re := cov_jac R
  have hp : 0 < A.det.re := det_posReal (cov_pos hr)
  have ht0 : LinearMap.det T ≠ 0 := by rw [ht]; exact hp.ne'
  have htm := T.continuous_of_finiteDimensional.measurable
  let f := fun y => ENNReal.ofReal ((π ^ Fintype.card I)⁻¹ * weight A⁻¹ y)
  have hf : Measurable f := by
    unfold f weight quad mulVec dotProduct
    simp only [Pi.star_apply]
    fun_prop
  have hs (x : I → ℂ) : ENNReal.ofReal (density 1 x) = f (T x) := by
    change ENNReal.ofReal (density 1 x) = f (R *ᵥ x)
    simp only [density,det_one,Complex.one_re,inv_one,mul_one,f,weight,A,whiten_quad hr]
  have he (y : I → ℂ) :
      ENNReal.ofReal (density A y) = ENNReal.ofReal A.det.re⁻¹ * f y := by
    unfold density f
    rw [mul_comm _ A.det.re⁻¹,mul_assoc,ENNReal.ofReal_mul (inv_pos.mpr hp).le]
  change (oneLaw 1).map T = oneLaw A
  ext s h
  unfold oneLaw
  rw [Measure.map_apply htm h,withDensity_apply _ (htm h),withDensity_apply _ h]
  simp_rw [hs,he]
  rw [← setLIntegral_map h hf htm,Measure.map_linearMap_addHaar_eq_smul_addHaar _ ht0,
      ht,abs_of_pos (inv_pos.mpr hp),Measure.restrict_smul,lintegral_smul_measure,
      lintegral_const_mul _ hf]
  rfl

#print axioms oneLaw_map
end PriorCheck.Wish