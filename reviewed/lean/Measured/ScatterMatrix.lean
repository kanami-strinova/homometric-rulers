import ScatterComplete
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate
noncomputable section
namespace PriorCheck.Scatter
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

abbrev Axis (I : Type) := I × I × Bool

def cell (z : I → ℂ) (u : Axis I) : ℝ :=
  let a := conj (z u.1) * z u.2.1
  if u.2.2 then a.im else a.re

def rawB (θ : Axis I → ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => ((θ (i,j,false) : ℂ) - (θ (i,j,true) : ℂ)*Complex.I)/2

def precision (θ : Axis I → ℝ) : Matrix I I ℂ :=
  1 - (rawB θ + (rawB θ)ᴴ)

def mass (z : I → ℂ) : ℝ := ∑ i, ‖z i‖^2

omit [DecidableEq I] in
lemma quad_conj (A : Matrix I I ℂ) (z : I → ℂ) :
    star z ⬝ᵥ Aᴴ *ᵥ z = conj (star z ⬝ᵥ A *ᵥ z) := by
  rw [dotProduct_mulVec,← star_mulVec,star_dotProduct]
  rfl

omit [DecidableEq I] in
lemma evalB (θ : Axis I → ℝ) (z : I → ℂ) :
    2 * (star z ⬝ᵥ rawB θ *ᵥ z).re = dot θ (cell z) := by
  simp only [dot, Fintype.sum_prod_type,Fintype.sum_bool, dotProduct,mulVec,
    Pi.star_apply,Complex.star_def, Complex.re_sum,mul_sum,cell,rawB,Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
  ring

omit [DecidableEq I] in
lemma mass_eq (z : I → ℂ) : (star z ⬝ᵥ z).re = mass z := by
  simp only [mass,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma quad_eq (θ : Axis I → ℝ) (z : I → ℂ) :
    (star z ⬝ᵥ precision θ *ᵥ z).re = mass z - dot θ (cell z) := by
  rw [precision,sub_mulVec,one_mulVec,add_mulVec,dotProduct_sub,dotProduct_add,
    quad_conj,Complex.sub_re,Complex.add_re,Complex.conj_re,mass_eq,← evalB]
  ring

omit [DecidableEq I] in
lemma cell_le (z : I → ℂ) (a : Axis I) : |cell z a| ≤ mass z := by
  have e (i : I) : ‖z i‖^2 ≤ mass z :=
    single_le_sum (f:=fun j => ‖z j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
  unfold cell
  dsimp only
  apply le_trans (b:=‖conj (z a.1) * z a.2.1‖)
  · split
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  rw [norm_mul,Complex.norm_conj]
  nlinarith only [e a.1,e a.2.1,sq_nonneg (‖z a.1‖-‖z a.2.1‖)]

lemma precision_pos (θ : Axis I → ℝ) (h : ∑ a, |θ a| < 1) :
    (precision θ).PosDef := by
  have he : (precision θ)ᴴ = precision θ := by
    simp [precision,add_comm]
  refine ⟨he,fun z hz => ?_⟩
  have real : (star z ⬝ᵥ precision θ *ᵥ z).im = 0 := by
    rw [← Complex.conj_eq_iff_im,← quad_conj,he]
  have mp : 0 < mass z := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    have p : 0 < ‖z i‖^2 := pow_pos (norm_pos_iff.mpr hi) _
    exact lt_of_lt_of_le p (single_le_sum (f:=fun j => ‖z j‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  have d : dot θ (cell z) < mass z := by
    apply lt_of_le_of_lt _ (mul_lt_of_lt_one_left mp h)
    rw [dot,sum_mul]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (cell_le z i) (abs_nonneg _)
  have r := sub_pos.mpr d
  rw [←quad_eq] at r
  exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨r.le,real.symm⟩)
    (fun h => r.ne (congrArg Complex.re h))

lemma precision_near : ∀ᶠ θ : Axis I → ℝ in 𝓝 0, (precision θ).PosDef := by
  have cv : Continuous (fun θ : Axis I → ℝ => ∑ i, |θ i|) := by fun_prop
  have va : (∑ i, |(0 : Axis I → ℝ) i|) < 1 := by simp
  exact ((cv.tendsto 0).eventually (gt_mem_nhds va)).mono precision_pos

#print axioms quad_eq
#print axioms precision_near
end PriorCheck.Scatter