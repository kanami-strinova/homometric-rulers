import InverseHilbert
import StatRisk
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open Wish (Mx law)
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]
    {S : Matrix I I ℝ} {R : Mx I} {f : (C → I → ℝ) → ℝ}
set_option maxHeartbeats 900000

def realData (R : Mx I) (Z : C → I → ℂ) (c : C) := Stat.realView (Wish.matAct R Z c)

/-- All real samples are recovered. No pairing or factor of two in the sample size. -/
theorem realData_law (C : Type) [Fintype C] (hs : S.PosDef) (hr : IsUnit R)
    (eq : R * Rᴴ = Stat.embed S) :
    MeasurePreserving (realData (C:=C) R) (law C 1) (Stat.iid (Stat.realNormal (Stat.factor hs)) C) := by
  have m : MeasurePreserving (Wish.matAct R) (law C 1) (law C (Stat.embed S)) := by
    exact ⟨Wish.matAct_meas _, (Wish.law_map C hr).trans (congrArg (law C) eq)⟩
  have r : MeasurePreserving (fun Z : C → I → ℂ => fun c => Stat.realView (Z c))
      (law C (Stat.embed S)) (Stat.iid (Stat.realNormal (Stat.factor hs)) C) := by
    rw [Wish.law_iid C (Stat.embedded_pos hs),←Stat.paired_covariance hs]
    exact measurePreserving_pi _ _ (fun _ => Stat.real_marginal _)
  exact r.comp m

theorem residual_vector (hs : S.PosDef) (hr : IsUnit R) (eq : R * Rᴴ = Stat.embed S)
    (m : Measurable f) (v : ℝ)
    (hi : Integrable (fun x => (f x-v)^2) (Stat.iid (Stat.realNormal (Stat.factor hs)) C)) :
    ∃ z : Space I C, (⇑z =ᵐ[law C 1] fun Z => f (realData R Z)-v) ∧
      ‖z‖^2 = ∫ x, (f x-v)^2 ∂Stat.iid (Stat.realNormal (Stat.factor hs)) C := by
  have p := realData_law C hs hr eq
  have a : Measurable (fun x => (f x-v)^2) := (m.sub measurable_const).pow_const _
  have h : MemLp (fun Z => f (realData R Z)-v) 2 (law C 1) :=
    (memLp_two_iff_integrable_sq ((m.comp p.measurable).sub measurable_const).aestronglyMeasurable).mpr
      ((p.integrable_comp a.aestronglyMeasurable).mpr hi)
  refine ⟨vec (law C 1) (fun Z => f (realData R Z)-v),?_,?_⟩
  · rw [vec,dif_pos h]
    exact h.coeFn_toLp
  · rw [←real_inner_self_eq_norm_sq,vec_inner h h,←p.map_eq,
      integral_map p.measurable.aemeasurable a.aestronglyMeasurable]
    simp only [sq]

theorem residual_of_square (hs : S.PosDef) (hr : IsUnit R) (eq : R * Rᴴ = Stat.embed S)
    (m : Measurable f) (v : ℝ)
    (hi : Integrable (fun x => (f x)^2) (Stat.iid (Stat.realNormal (Stat.factor hs)) C)) :
    ∃ z : Space I C, (⇑z =ᵐ[law C 1] fun Z => f (realData R Z)-v) ∧
      ‖z‖^2 = ∫ x, (f x-v)^2 ∂Stat.iid (Stat.realNormal (Stat.factor hs)) C := by
  have h := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr hi
  exact residual_vector hs hr eq m v
    ((memLp_two_iff_integrable_sq (m.sub measurable_const).aestronglyMeasurable).mp
      (h.sub (memLp_const v)))

#print axioms realData_law
#print axioms residual_vector
#print axioms residual_of_square
end PriorCheck.Inverse