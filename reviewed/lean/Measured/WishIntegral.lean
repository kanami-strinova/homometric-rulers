import WishBasic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

lemma det_posReal (hA : A.PosDef) : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1

lemma det_real (hA : A.PosDef) : (A.det.re : ℂ) = A.det :=
  Complex.ext rfl (Complex.pos_iff.mp hA.det_pos).2

lemma det_inv_re (hA : A.PosDef) : (A⁻¹).det.re = A.det.re⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv, ← det_real hA, ← Complex.ofReal_inv, Complex.ofReal_re,Complex.ofReal_re]

lemma det_square (R : Mx I) : Complex.normSq R.det = (Rᴴ * R).det.re := by
  rw [det_mul,det_conjTranspose,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem weight_int (hA : A.PosDef) :
    (∫ x, weight A x) = A.det.re⁻¹ * π ^ Fintype.card I := by
  let R := hA.posSemidef.sqrt
  have hr : Rᴴ * R = A := by
    rw [show Rᴴ = R from hA.posSemidef.posSemidef_sqrt.1]
    exact hA.posSemidef.sqrt_mul_self
  let T := (Matrix.toLin' R).restrictScalars ℝ
  have ht : LinearMap.det T = A.det.re := by
    unfold T
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,LinearMap.det_toLin',det_square,hr]
  have hne : LinearMap.det T ≠ 0 := ht.symm ▸ (det_posReal hA).ne'
  have hw : weight A = fun x => radial (T x) := funext fun x =>
    (congrArg (fun M => weight M x) hr.symm).trans (weight_square R x)
  rw [hw, ← integral_map T.continuous_of_finiteDimensional.measurable.aemeasurable
      radial_meas.aestronglyMeasurable, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hne,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),ht,
      abs_of_pos (inv_pos.mpr (det_posReal hA)),radial_int,smul_eq_mul]

#print axioms weight_int
end PriorCheck.Wish