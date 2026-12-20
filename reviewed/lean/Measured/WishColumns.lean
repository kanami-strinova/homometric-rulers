import WishPair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

variable {J : Type} [Fintype J]

def joint (A : Mx I) (Z : J → I → ℂ) : ℝ := ∏ j, density A (Z j)
def likelihood (A : Mx I) (Z : J → I → ℂ) : ℝ := ∏ j, ratio A (Z j)
def law (J : Type) [Fintype J] (A : Mx I) : Measure (J → I → ℂ) :=
  volume.withDensity (fun Z => ENNReal.ofReal (joint A Z))

lemma joint_meas (A : Mx I) : Measurable (joint (J:=J) A) := by
  unfold joint density weight quad mulVec dotProduct
  simp only [Pi.star_apply]
  fun_prop

lemma likelihood_meas (A : Mx I) : Measurable (likelihood (J:=J) A) := by
  unfold likelihood ratio quad mulVec dotProduct
  simp only [Pi.star_apply]
  fun_prop

lemma joint_pos (hA : A.PosDef) (Z : J → I → ℂ) : 0 < joint A Z :=
  prod_pos (fun j _ => density_pos hA (Z j))

lemma joint_int (J : Type) [Fintype J] (hA : A.PosDef) :
    (∫ Z : J → I → ℂ, joint A Z) = 1 := by
  unfold joint
  rw [integral_fintype_prod_eq_prod (E:=fun _ => I → ℂ) J (fun _ z => density A z)]
  simp [density_int hA]

lemma joint_integrable (J : Type) [Fintype J] (hA : A.PosDef) :
    Integrable (joint (J:=J) A) := by
  by_contra h
  exact one_ne_zero ((joint_int J hA).symm.trans (integral_undef h))

theorem law_prob (J : Type) [Fintype J] (hA : A.PosDef) :
    IsProbabilityMeasure (law J A) := by
  constructor
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (joint_integrable J hA)
        (Filter.Eventually.of_forall (fun Z => (joint_pos hA Z).le)),
      joint_int J hA,ENNReal.ofReal_one]

lemma law_integral (hA : A.PosDef) (f : (J → I → ℂ) → ℝ) :
    (∫ Z, f Z ∂law J A) = ∫ Z, joint A Z * f Z := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (joint_meas A).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (joint_pos hA _).le,smul_eq_mul]

lemma joint_ratio (A : Mx I) (Z : J → I → ℂ) :
    joint 1 Z * likelihood A Z = joint A Z := by
  simp only [joint,likelihood,← prod_mul_distrib,density_ratio]

theorem change_law (J : Type) [Fintype J] (A : Mx I) :
    law J A = (law J 1).withDensity (fun Z => ENNReal.ofReal (likelihood A Z)) := by
  unfold law
  rw [← withDensity_mul _ (joint_meas _).ennreal_ofReal (likelihood_meas A).ennreal_ofReal]
  congr 1
  ext Z
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (joint_pos PosDef.one Z).le,joint_ratio]

theorem gram (J : Type) [Fintype J] (hA : A.PosDef) (hB : B.PosDef)
    (hP : (prec A B).PosDef) :
    (∫ Z, likelihood A Z * likelihood B Z ∂law J 1) =
      (1 - (A - 1) * (B - 1)).det.re⁻¹ ^ Fintype.card J := by
  rw [law_integral PosDef.one]
  simp only [joint,likelihood,← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (E:=fun _ => I → ℂ) J
    (fun _ z => density 1 z * (ratio A z * ratio B z))]
  simp [pair_int hA hB hP]

#print axioms law_prob
#print axioms change_law
#print axioms gram
end PriorCheck.Wish