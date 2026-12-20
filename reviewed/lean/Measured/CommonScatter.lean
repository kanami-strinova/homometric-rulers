import ScatterPatch
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I C J : Type} [Fintype I] [Fintype C] [DecidableEq I]
set_option maxHeartbeats 1400000

def Agrees (C : Type) [Fintype C] (T : Param I → ℝ)
    (P : Fn (Axis I)) (θ : Param I) :=
  θ ∈ cone I ∧ Integrable (fun Z => P (scatter Z)) (model C θ) ∧
    (∫ Z, P (scatter Z) ∂model C θ) = T θ

/-- An alternative to polynomial continuation on the whole cone.
    Overlap of the neighbourhoods and completeness in any one of them
    give equality on raw data outside a Lebesgue null set. -/
theorem glue (C : Type) [Fintype C] (T : Param I → ℝ)
    (P : Param I → Fn (Axis I)) (pol : ∀ θ ∈ cone I, Poly (P θ))
    (loc : ∀ θ ∈ cone I, ∀ᶠ u in 𝓝 θ, Agrees C T (P θ) u)
    {x y : Param I} (hx : x ∈ cone I) (hy : y ∈ cone I) :
    (fun Z : C → I → ℂ => P x (scatter Z)) =ᵐ[volume] (fun Z => P y (scatter Z)) := by
  let R := fun a b => (fun Z : C → I → ℂ => P a (scatter Z)) =ᵐ[volume]
    (fun Z => P b (scatter Z))
  refine (cone_convex I).isPreconnected.induction₂ R ?_
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy
  intro a ha
  filter_upwards [self_mem_nhdsWithin,
    (eventually_eventually_nhds.mpr (loc a ha)).filter_mono nhdsWithin_le_nhds] with b hb u
  have z := local_complete (C:=C) b (Wick.sub_poly (pol a ha) (pol b hb)) (by
    filter_upwards [u,loc b hb] with t s r
    exact ⟨s.1,s.2.1.sub r.2.1,by rw [integral_sub s.2.1 r.2.1,s.2.2,r.2.2,sub_self]⟩)
  exact z.mono (fun _ he => sub_eq_zero.mp he)

lemma zero_cone : (0 : Param I) ∈ cone I := precision_near.self_of_nhds

/-- The rule computed at identity inherits all pointwise risk inequalities
    from locally unbiased scatter polynomial rules. The loss can be any
    measurable or nonmeasurable function with an integrable local value. -/
theorem common_scatter_rule (C : Type) [Fintype C] [Fintype J]
    (T : Param I → J → ℝ) (P : Param I → J → Fn (Axis I))
    (pol : ∀ θ ∈ cone I, ∀ i, Poly (P θ i))
    (loc : ∀ θ ∈ cone I, ∀ i, ∀ᶠ u in 𝓝 θ, Agrees C (fun a => T a i) (P θ i) u) :
    let f := fun (θ : Param I) (Z : C → I → ℂ) i => P θ i (scatter Z)
    Measurable (f 0) ∧ ∀ θ ∈ cone I,
      f 0 =ᵐ[model C θ] f θ ∧
      (∀ i, Integrable (fun Z => f 0 Z i) (model C θ) ∧
        (∫ Z, f 0 Z i ∂model C θ) = T θ i) ∧
      ∀ (loss : (J → ℝ) → ℝ) (b : ℝ),
        Integrable (fun Z => loss (f θ Z)) (model C θ) →
        (∫ Z, loss (f θ Z) ∂model C θ) ≤ b →
        Integrable (fun Z => loss (f 0 Z)) (model C θ) ∧
        (∫ Z, loss (f 0 Z) ∂model C θ) ≤ b := by
  intro f
  refine ⟨measurable_pi_lambda _ (fun i =>
    (Wick.measurable_poly (pol 0 zero_cone i)).comp scatter_meas),?_⟩
  intro θ ht
  have eq : f 0 =ᵐ[model C θ] f θ := by
    apply (withDensity_absolutelyContinuous volume _).ae_le
    have all : ∀ᵐ Z ∂volume, ∀ i, f 0 Z i = f θ Z i := ae_all_iff.mpr fun i =>
      glue C (fun a => T a i) (fun a => P a i) (fun a h => pol a h i)
        (fun a h => loc a h i) zero_cone ht
    exact all.mono fun _ u => funext u
  refine ⟨eq,?_,?_⟩
  · intro i
    have a := (loc θ ht i).self_of_nhds
    have e : (fun Z => f 0 Z i) =ᵐ[model C θ] (fun Z => f θ Z i) :=
      eq.mono fun _ h => congrFun h i
    exact ⟨a.2.1.congr e.symm,(integral_congr_ae e).trans a.2.2⟩
  intro loss b h l
  have e : (fun Z => loss (f 0 Z)) =ᵐ[model C θ] (fun Z => loss (f θ Z)) :=
    eq.mono fun _ he => congrArg loss he
  exact ⟨h.congr e.symm,(integral_congr_ae e).trans_le l⟩

#print axioms glue
#print axioms common_scatter_rule
end PriorCheck.Scatter