import ScatterWish
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
set_option maxHeartbeats 1400000

abbrev Param (I : Type) := Axis I → ℝ
def cone (I : Type) [Fintype I] [DecidableEq I] : Set (Param I) :=
  {θ | (precision θ).PosDef}

lemma in_cone (θ : Param I) :
    θ ∈ cone I ↔ ∀ z : I → ℂ, z ≠ 0 → dot θ (cell z) < mass z := by
  have he : (precision θ)ᴴ = precision θ := by simp [precision,add_comm]
  constructor
  · intro h z hz
    have e := (Complex.pos_iff.mp (h.2 z hz)).1
    rwa [quad_eq,sub_pos] at e
  intro h
  refine ⟨he,fun z hz => Complex.pos_iff.mpr ⟨?_,?_⟩⟩
  · rw [quad_eq,sub_pos]; exact h z hz
  · symm
    rw [← Complex.conj_eq_iff_im,← quad_conj,he]

lemma cone_convex (I : Type) [Fintype I] [DecidableEq I] : Convex ℝ (cone I) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb e
  rw [in_cone] at hx hy ⊢
  intro z hz
  have l : dot (a • x + b • y) (cell z) =
      a * dot x (cell z) + b * dot y (cell z) := by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_sum,mul_assoc]
  rw [l]
  nlinarith only [mul_lt_mul_of_pos_left (hx z hz) ha,
    mul_lt_mul_of_pos_left (hy z hz) hb,congrArg (fun r => r * mass z) e]

def model (C : Type) [Fintype C] (θ : Param I) := law C (precision θ)⁻¹

lemma translate (θ u : Param I) (Z : C → I → ℂ) :
    kernel (precision (θ+u)) Z = kernel (precision θ) Z * Real.exp (dot u (scatter Z)) := by
  have e : dot (θ+u) (scatter Z) = dot θ (scatter Z) + dot u (scatter Z) := by
    simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
  rw [density_eq,density_eq,e,Real.exp_add,mul_assoc]

theorem local_complete (θ : Param I) {P : Fn (Axis I)} (p : Poly P)
    (h : ∀ᶠ u in 𝓝 θ, u ∈ cone I ∧ Vanish (model C u) (fun Z => P (scatter Z))) :
    ∀ᵐ Z : C → I → ℂ, P (scatter Z) = 0 := by
  let r := kernel (C:=C) (precision θ)
  have pos (Z : C → I → ℂ) : 0 < r Z := prod_pos fun _ _ => Real.exp_pos _
  have l : LocalZero volume scatter (fun Z => r Z * P (scatter Z)) := by
    have cv : Tendsto (fun u => θ+u) (𝓝 0) (𝓝 θ) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun u => θ+u)).tendsto 0
    filter_upwards [cv.eventually h] with u hu
    have v := vanish_weight (A:=precision (θ+u)) hu.1 hu.2
    simpa only [r,translate,mul_right_comm (kernel _ _) (Real.exp _)] using v
  have v := (l.poly scatter_meas p).base
  have eq := (integral_eq_zero_iff_of_nonneg
    (fun Z => show 0 ≤ r Z * P (scatter Z) * P (scatter Z) from
      by rw [mul_assoc]; exact mul_nonneg (pos _).le (mul_self_nonneg _)) v.1).mp v.2
  filter_upwards [eq] with Z hz
  change r Z * P (scatter Z) * P (scatter Z) = 0 at hz
  rw [mul_assoc] at hz
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pos Z).ne')

#print axioms cone_convex
#print axioms local_complete
end PriorCheck.Scatter