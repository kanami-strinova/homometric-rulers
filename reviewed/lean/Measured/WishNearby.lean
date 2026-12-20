import WishResponse
import ScatterCone

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

open Filter
open scoped Topology
set_option maxHeartbeats 1400000

omit [Fintype I] in
lemma continuous_encode (I : Type) [DecidableEq I] :
    Continuous (Scatter.encode (I:=I)) := by
  apply continuous_pi
  intro p
  simp only [Scatter.encode]
  split <;> fun_prop

lemma eventually_pd {α : Type} {F : Filter α} {U : α → Mx I}
    (hu : Tendsto U F (𝓝 1)) :
    ∀ᶠ a in F, (U a).IsHermitian → (U a).PosDef := by
  have he : Scatter.encode (1 : Mx I) ∈ Scatter.cone I := by
    simpa only [inv_one] using (Scatter.cone_covers (PosDef.one (n:=I) (R:=ℂ))).1
  have hv := ((continuous_encode I).continuousAt.tendsto.comp hu).eventually
    ((Scatter.cone_open I).eventually_mem he)
  filter_upwards [hv] with a ha hh
  change (Scatter.precision (Scatter.encode (U a))).PosDef at ha
  rwa [Scatter.decoded hh] at ha

lemma tends_inv_one {α : Type} {F : Filter α} {U : α → Mx I}
    (hu : Tendsto U F (𝓝 1)) : Tendsto (fun a => (U a)⁻¹) F (𝓝 1) := by
  have hc : ContinuousAt Inv.inv (1 : Mx I) := by
    apply continuousAt_matrix_inv
    simp only [det_one,show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  simpa only [Function.comp_def,inv_one] using hc.tendsto.comp hu

theorem eventually_kernel_domain (I : Type) [Fintype I] [DecidableEq I] :
    ∀ᶠ p in 𝓝 ((0 : Mx I), (0 : Mx I)), p.1.IsHermitian → p.2.IsHermitian →
      (1 + p.1).PosDef ∧ (1 + p.2).PosDef ∧ (prec (1 + p.1) (1 + p.2)).PosDef := by
  let F := 𝓝 ((0 : Mx I), (0 : Mx I))
  have hu : Tendsto (fun p : Mx I × Mx I => 1 + p.1) F (𝓝 1) := by
    simpa only [add_zero] using (continuous_const.add continuous_fst :
      Continuous (fun p : Mx I × Mx I => 1 + p.1)).tendsto (0,0)
  have hv : Tendsto (fun p : Mx I × Mx I => 1 + p.2) F (𝓝 1) := by
    simpa only [add_zero] using (continuous_const.add continuous_snd :
      Continuous (fun p : Mx I × Mx I => 1 + p.2)).tendsto (0,0)
  have hp : Tendsto (fun p : Mx I × Mx I => prec (1 + p.1) (1 + p.2)) F (𝓝 1) := by
    simpa only [prec,add_sub_cancel_right] using
      ((tends_inv_one hu).add (tends_inv_one hv)).sub (tendsto_const_nhds (x:=(1:Mx I)))
  filter_upwards [eventually_pd hu,eventually_pd hv,eventually_pd hp] with p a b c h k
  have ha := a (isHermitian_one.add h)
  have hb := b (isHermitian_one.add k)
  exact ⟨ha,hb,c ((ha.inv.1.add hb.inv.1).sub isHermitian_one)⟩

theorem eventually_shifted_kernel (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] :
    ∀ᶠ p in 𝓝 ((0 : Mx I), (0 : Mx I)), p.1.IsHermitian → p.2.IsHermitian →
      Integrable (fun Z => likelihood (1 + p.1) Z * likelihood (1 + p.2) Z) (law J 1) ∧
      ((∫ Z, likelihood (1 + p.1) Z * likelihood (1 + p.2) Z ∂law J 1) : ℂ) =
        (1 - p.1 * p.2).det⁻¹ ^ Fintype.card J := by
  filter_upwards [eventually_kernel_domain I] with p h hh hk
  obtain ⟨ha,hb,hp⟩ := h hh hk
  exact ⟨gram_integrable J ha hb hp, shifted_kernel J ha hb hp⟩

#print axioms eventually_shifted_kernel
theorem eventually_square_integrable (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] :
    ∀ᶠ H in 𝓝 (0 : Mx I), H.IsHermitian →
      (1 + H).PosDef ∧ Integrable (fun Z => likelihood (1 + H) Z ^ 2) (law J 1) := by
  have hc : Tendsto (fun H : Mx I => (H,H)) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_id).tendsto 0
  filter_upwards [hc.eventually (eventually_kernel_domain I)] with H h hh
  obtain ⟨ha,hb,hp⟩ := h hh hh
  exact ⟨ha, by simpa only [sq] using gram_integrable J ha hb hp⟩

#print axioms eventually_square_integrable
#print axioms eventually_kernel_domain
end PriorCheck.Wish