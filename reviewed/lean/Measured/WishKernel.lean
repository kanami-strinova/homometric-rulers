import WishColumns

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

variable {J : Type} [Fintype J]

lemma gram_det (hA : A.PosDef) (hB : B.PosDef) (hP : (prec A B).PosDef) :
    0 < (1 - (A - 1) * (B - 1)).det := by
  rw [pair_det hA hB,← det_real hA,← det_real hB,← det_real hP,
      ← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact Complex.pos_iff.mpr ⟨mul_pos (mul_pos (det_posReal hA) (det_posReal hP))
    (det_posReal hB),rfl⟩

theorem gram_integrable (J : Type) [Fintype J] (hA : A.PosDef) (hB : B.PosDef)
    (hP : (prec A B).PosDef) :
    Integrable (fun Z => likelihood A Z * likelihood B Z) (law J 1) := by
  by_contra hf
  have hp := (Complex.pos_iff.mp (gram_det hA hB hP)).1
  exact (pow_pos (inv_pos.mpr hp) (Fintype.card J)).ne'
    ((gram J hA hB hP).symm.trans (integral_undef hf))

theorem shifted_kernel (J : Type) [Fintype J] {H K : Mx I}
    (hK : (1 + K).PosDef) (hH : (1 + H).PosDef) (hP : (prec (1 + K) (1 + H)).PosDef) :
    ((∫ Z, likelihood (1 + K) Z * likelihood (1 + H) Z ∂law J 1) : ℂ) =
      (1 - K * H).det⁻¹ ^ Fintype.card J := by
  have hd := (Complex.pos_iff.mp (gram_det hK hH hP)).2
  simp only [add_sub_cancel_left] at hd
  simp only [← Complex.ofReal_mul]
  rw [integral_complex_ofReal,gram J hK hH hP,Complex.ofReal_pow,Complex.ofReal_inv]
  simp only [add_sub_cancel_left]
  rw [show ((1 - K * H).det.re : ℂ) = (1 - K * H).det from Complex.ext rfl hd]

theorem likelihood_integral (hA : A.PosDef) (f : (J → I → ℂ) → ℝ) :
    (∫ Z, f Z ∂law J A) = ∫ Z, likelihood A Z * f Z ∂law J 1 := by
  rw [law_integral hA,law_integral PosDef.one]
  simp only [← mul_assoc,joint_ratio]

theorem cross_mean (J : Type) [Fintype J] (hA : A.PosDef) (hB : B.PosDef)
    (hP : (prec A B).PosDef) :
    (∫ Z, likelihood B Z ∂law J A) =
      (1 - (A - 1) * (B - 1)).det.re⁻¹ ^ Fintype.card J := by
  rw [likelihood_integral hA,gram J hA hB hP]

theorem likelihood_exp (A : Mx I) (Z : J → I → ℂ) :
    likelihood A Z = A.det.re⁻¹ ^ Fintype.card J *
      Real.exp (∑ j, quad (1 - A⁻¹) (Z j)) := by
  simp only [likelihood,ratio,prod_mul_distrib,prod_const,card_univ,← Real.exp_sum,
    quad,sub_mulVec,dotProduct_sub,Complex.sub_re]

def columns (Z : J → I → ℂ) : Matrix I J ℂ := Matrix.of (fun i j => Z j i)
def scatter (Z : J → I → ℂ) : Mx I := columns Z * (columns Z)ᴴ

omit [DecidableEq I] in
lemma trace_scatter (M : Mx I) (Z : J → I → ℂ) :
    (M * scatter Z).trace.re = ∑ j, quad M (Z j) := by
  unfold scatter
  rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,columns,of_apply,
    Complex.re_sum,quad,mulVec,dotProduct,Pi.star_apply]

theorem likelihood_scatter (A : Mx I) (Z : J → I → ℂ) :
    likelihood A Z = A.det.re⁻¹ ^ Fintype.card J *
      Real.exp ((1 - A⁻¹) * scatter Z).trace.re := by
  rw [likelihood_exp,trace_scatter]

#print axioms likelihood_scatter
#print axioms gram_integrable
#print axioms shifted_kernel
#print axioms cross_mean
#print axioms likelihood_exp
end PriorCheck.Wish