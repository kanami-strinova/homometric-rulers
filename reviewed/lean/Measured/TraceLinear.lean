import TraceSynthesis
import GramProjection
open Finset Classical Matrix
open scoped InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot Inverse
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {n : ℕ}
set_option maxHeartbeats 750000

theorem jet_linear (C : Type) [Fintype C] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∃ U : Tensor (Fin n) I →ₗ[ℝ] Space I C,
      (∀ X : Mx I, X.IsHermitian → U (purePower (Fin n) X) = score C X n) ∧
      ∀ h, ‖U h‖^2 ≤ (⟪h,applyKernel (Slot.gram (Fintype.card C)) h⟫_ℂ).re := by
  choose u mem mix le using fun v : Tensor (Fin n) I => synthesis C (symProj v) (symProj_mem v)
  have add (x y) : u (x+y) = u x + u y := by
    apply jet_ext (mem _) (Submodule.add_mem _ (mem _) (mem _))
    intro Y hy
    rw [inner_add_left,mix _ Y hy,mix _ Y hy,mix _ Y hy,map_add,map_add,
      inner_add_right,Complex.add_re]
  have mul (c : ℝ) (x) : u (c • x) = c • u x := by
    apply jet_ext (mem _) (Submodule.smul_mem _ _ (mem _))
    intro Y hy
    rw [real_inner_smul_left,mix _ Y hy,mix _ Y hy,← Complex.coe_smul,
      map_smul,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  let U : Tensor (Fin n) I →ₗ[ℝ] Space I C := ⟨⟨u,add⟩,mul⟩
  refine ⟨U,?_,fun h => (le h).trans (symProj_energy _ h)⟩
  intro X hx
  apply jet_ext (mem _) (jet_mem hx)
  intro Y hy
  change ⟪u _,score C Y n⟫_ℝ = _
  rw [mix _ _ hy,symProj_fix (hermSpan_power _ X),coefficient_pair,hy.eq,
    score_pair C hx hy,if_pos rfl]

theorem response (z : Space I C) (n : ℕ) :
    ∃ L : Tensor (Fin n) I →ₗ[ℝ] ℝ,
      (∀ X : Mx I, X.IsHermitian → L (purePower (Fin n) X) = ⟪z,score C X n⟫_ℝ) ∧
      ∀ h, (L h)^2 ≤ ‖z‖^2 * (⟪h,applyKernel (Slot.gram (Fintype.card C)) h⟫_ℂ).re := by
  obtain ⟨U,ev,le⟩ := jet_linear C I n
  let L : Tensor (Fin n) I →ₗ[ℝ] ℝ := {
    toFun := fun h => ⟪z,U h⟫_ℝ
    map_add' := fun x y => by rw [map_add,inner_add_right]
    map_smul' := fun c x => by rw [map_smul,real_inner_smul_right]; rfl }
  refine ⟨L,fun X hx => congrArg (fun y => ⟪z,y⟫_ℝ) (ev _ hx),?_⟩
  intro h
  change ⟪z,U h⟫_ℝ^2 ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le h) (sq_nonneg ‖z‖))
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z (U h)) 2

#print axioms jet_linear
#print axioms response
end PriorCheck.TraceGram
