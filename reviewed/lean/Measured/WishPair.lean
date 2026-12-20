import WishIntegral

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

/-- One proper complex Gaussian column, covariance A. -/
def density (A : Mx I) (x : I → ℂ) : ℝ :=
  ((π ^ Fintype.card I)⁻¹ * A.det.re⁻¹) * weight A⁻¹ x

def ratio (A : Mx I) (x : I → ℂ) : ℝ :=
  A.det.re⁻¹ * Real.exp (quad 1 x - quad A⁻¹ x)

def prec (A B : Mx I) := A⁻¹ + B⁻¹ - 1

lemma density_pos (hA : A.PosDef) (x : I → ℂ) : 0 < density A x := by
  have ha := det_posReal hA
  unfold density weight
  positivity

lemma density_int (hA : A.PosDef) : (∫ x, density A x) = 1 := by
  unfold density
  rw [integral_const_mul,weight_int hA.inv,det_inv_re hA,inv_inv]
  have ha := det_posReal hA
  field_simp
  ring

lemma density_ratio (A : Mx I) (x : I → ℂ) :
    density 1 x * ratio A x = density A x := by
  simp only [density,ratio,weight,det_one,Complex.one_re,inv_one,mul_one]
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

lemma density_pair (A B : Mx I) (x : I → ℂ) :
    density 1 x * (ratio A x * ratio B x) =
    ((π ^ Fintype.card I)⁻¹ * A.det.re⁻¹ * B.det.re⁻¹) * weight (prec A B) x := by
  rw [← mul_assoc,density_ratio]
  unfold density ratio weight
  rw [mul_mul_mul_comm,← Real.exp_add]
  congr 2
  simp only [quad,prec,sub_mulVec,add_mulVec,dotProduct_sub,dotProduct_add,
    Complex.add_re,Complex.sub_re]
  ring

lemma pair_det (hA : A.PosDef) (hB : B.PosDef) :
    (1 - (A - 1) * (B - 1)).det = A.det * (prec A B).det * B.det := by
  rw [← det_mul,← det_mul]
  congr 1
  unfold prec
  rw [mul_sub A,mul_add,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit),
      sub_mul (1 + A * B⁻¹),add_mul,mul_assoc A B⁻¹,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hB.isUnit)]
  simp only [mul_one,one_mul,sub_mul,mul_sub]
  abel

theorem pair_int (hA : A.PosDef) (hB : B.PosDef) (hP : (prec A B).PosDef) :
    (∫ x, density 1 x * (ratio A x * ratio B x)) = (1 - (A - 1) * (B - 1)).det.re⁻¹ := by
  simp_rw [density_pair]
  rw [integral_const_mul,weight_int hP,pair_det hA hB,← det_real hA,← det_real hB,
    ← det_real hP,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  have ha := det_posReal hA
  have hb := det_posReal hB
  have hp := det_posReal hP
  field_simp
  ring

#print axioms density_int
#print axioms pair_int
end PriorCheck.Wish