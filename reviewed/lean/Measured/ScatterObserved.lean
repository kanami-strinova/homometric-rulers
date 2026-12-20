import CenteredWish
import StatRisk
import StatPoly
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 350000

def realRule (N : ℕ) (P : Mx I → J → Fn (Axis I))
    (x : Fin N → I → ℝ) := evalRule P 1 (Stat.fromReal N x)

omit [Fintype J] in
lemma paired_expectation {S : Matrix I I ℝ} (hs : S.PosDef) (N : ℕ)
    {f : (Fin (N/2) → I → ℂ) → ℝ} (hf : Measurable f) :
    (∫ x, f (Stat.fromReal N x) ∂Stat.observations hs N) =
    ∫ Z, f Z ∂law (Fin (N/2)) (Stat.embed S) := by
  have p := Stat.pair_forward hs N
  rw [←p.map_eq,integral_map p.measurable.aemeasurable hf.aestronglyMeasurable]

/-- Finite-degree reduction on the original N real observations. No input
    integrability, global unbiasedness, or identity/local compatibility
    premise is needed. Local polynomials must still be constructed. -/
theorem observed_rule (N : ℕ) (T : Mx I → J → ℝ) (P : Mx I → J → Fn (Axis I))
    (pol : ∀ A : Mx I, A.PosDef → ∀ i, Poly (P A i))
    (loc : LocalMean (Fin (N/2)) T P) :
    Measurable (realRule N P) ∧
    ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
      (∀ i, Integrable (fun x => realRule N P x i) (Stat.observations hs N) ∧
        (∫ x, realRule N P x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
      ∀ v : J → ℝ,
        Integrable (fun x => ∑ i, (realRule N P x i - v i)^2) (Stat.observations hs N) ∧
        (∫ x, ∑ i, (realRule N P x i - v i)^2 ∂Stat.observations hs N) =
        ∫ Z, ∑ i, (evalRule P (Stat.embed S) Z i - v i)^2
          ∂law (Fin (N/2)) (Stat.embed S) := by
  obtain ⟨mf,all⟩ := centered_wish (Fin (N/2)) T P pol loc
  have m := (Stat.pair_forward (PosDef.one (n:=I) (R:=ℝ)) N).measurable
  refine ⟨mf.comp m,?_⟩
  intro S hs
  have push := Stat.pair_forward hs N
  have a := Stat.embedded_pos hs
  obtain ⟨eq,mean⟩ := all _ a
  constructor
  · intro i
    have mi := (measurable_pi_apply i).comp mf
    exact ⟨(push.integrable_comp mi.aestronglyMeasurable).mpr (mean i).1,
      (paired_expectation hs N mi).trans (mean i).2⟩
  intro v
  let f := fun Z : Fin (N/2) → I → ℂ => ∑ i, (evalRule P 1 Z i - v i)^2
  have g : Measurable f := Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp mf).sub measurable_const).pow_const _
  have h : Integrable f (law (Fin (N/2)) (Stat.embed S)) := by
    let L := fun i x => (P 1 i x - v i)^2
    have q (i : J) : Poly (L i) :=
      (Wick.sub_poly (pol 1 PosDef.one i) (.const (v i))).pow 2
    unfold f evalRule
    have u : Poly (fun x => ∑ i, (P 1 i x - v i)^2) := Stat.psum univ L q
    exact wish_poly_int (Fin (N/2)) (A:=Stat.embed S) a (P:=fun x => ∑ i, (P 1 i x - v i)^2) u
  refine ⟨(push.integrable_comp g.aestronglyMeasurable).mpr h,
    (paired_expectation hs N g).trans (integral_congr_ae ?_)⟩
  filter_upwards [eq] with Z e
  unfold f
  exact sum_congr rfl fun i _ => by rw [e]

#print axioms observed_rule
end PriorCheck.Scatter