import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Finset MeasureTheory Matrix 
open scoped Real ComplexConjugate ENNReal 
noncomputable section
namespace PriorCheck.Wish
def scalarWeight (z : ℂ) : ℝ := Real.exp (-Complex.normSq z)
lemma scalar_int : (∫ z, scalarWeight z) = π := by
  let f := fun t : ℝ => Real.exp (-1 * t ^ 2)
  have e (z : ℂ) : scalarWeight z =
      (fun p : ℝ × ℝ => f p.1 * f p.2) (Complex.measurableEquivRealProd z) := by
    simp only [scalarWeight,f,Complex.measurableEquivRealProd_apply,← Real.exp_add,Complex.normSq_apply]
    congr 1;ring
  rw [funext e,Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ p, f p.1 * f p.2 ∂(volume.prod volume)) = π
  rw [integral_prod_mul f f]
  unfold f
  rw [integral_gaussian,div_one,Real.mul_self_sqrt Real.pi_pos.le]

variable {I : Type} [Fintype I]
abbrev Mx (I : Type) := Matrix I I ℂ
def radial (x : I → ℂ) : ℝ := ∏ i, scalarWeight (x i)

lemma radial_int (I : Type) [Fintype I] : (∫ x : I → ℂ, radial x) = π^Fintype.card I := by
  unfold radial
  rw [integral_fintype_prod_eq_prod (E:=fun _ => ℂ) I (fun _ z => scalarWeight z)]
  simp [scalar_int]

lemma radial_meas : Measurable (radial (I:=I)) := by
  unfold radial scalarWeight
  simp_rw [Complex.normSq_eq_norm_sq]
  fun_prop

def quad (A : Mx I) (x : I → ℂ) : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re
def weight (A : Mx I) (x : I → ℂ) : ℝ := Real.exp (-quad A x)

lemma radial_eq (x : I → ℂ) :
    radial x = Real.exp (-(star x ⬝ᵥ x).re) := by
  simp only [radial,scalarWeight,dotProduct,Complex.re_sum,← Real.exp_sum,sum_neg_distrib]
  apply congrArg Real.exp
  apply congrArg Neg.neg
  refine sum_congr rfl fun i _ => ?_
  change _ = (conj (x i)*x i).re
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

lemma weight_square (R : Mx I) (x : I → ℂ) :
    weight (Rᴴ * R) x = radial (R *ᵥ x) := by
  rw [radial_eq,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rfl

#print axioms scalar_int
#print axioms radial_int
#print axioms weight_square
end PriorCheck.Wish