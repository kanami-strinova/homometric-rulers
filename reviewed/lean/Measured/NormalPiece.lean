import Monomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace LinearCode.Gauss.Normal
variable {I : Type} {f : Fn I}

lemma measurable_select {B : Type} [Fintype B] (p : B → (I → ℝ) → Prop)
    [∀ x : I → ℝ, DecidablePred fun i => p i x]
    (hp : ∀ i, MeasurableSet {x | p i x}) (s : Finset B) (a : Finset B → ℝ) :
    Measurable (fun x => a (s.filter fun i => p i x)) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp only [filter_empty]; exact measurable_const
  | @insert i s _ ih =>
    have h : Measurable (fun x => if p i x then a (insert i (s.filter fun j => p j x))
                                      else a (s.filter fun j => p j x)) :=
      Measurable.ite (hp i) (ih (fun u => a (insert i u))) (ih a)
    convert h using 1
    funext x
    by_cases q : p i x <;> simp [filter_insert,q]

theorem piece_measurable (p : Piece f) : Measurable f := by
  induction p with
  | const => exact measurable_const
  | coord i => exact measurable_pi_apply i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | @select B _ a d _ ih =>
    classical
    apply measurable_select (fun i x => ∀ j, d i x ≤ d j x) _ univ a
    intro i
    have e : {x | ∀ j, d i x ≤ d j x} = ⋂ j, {x | d i x ≤ d j x} := by ext; simp
    rw [e]
    exact MeasurableSet.iInter fun j => measurableSet_le (ih i) (ih j)

def law (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi fun _ => gaussianReal 0 1
instance prob (I : Type) [Fintype I] : IsProbabilityMeasure (law I) := by
  unfold law
  infer_instance

variable [Fintype I]

def expectation (f : Fn I) := ∫ x, f x ∂law I

theorem single_prod (e : I → ℕ)
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ => x^k) (gaussianReal 0 1))
    (hv : ∀ k : ℕ, (∫ x : ℝ, x^k ∂gaussianReal 0 1) = scalar k) :
    Integrable (monomial e) (law I) ∧ expectation (monomial e) = ∏ i, scalar (e i) := by
  letI : MeasureSpace ℝ := MeasureSpace.mk (gaussianReal 0 1)
  haveI : IsProbabilityMeasure (volume : Measure ℝ) :=
    (inferInstance : IsProbabilityMeasure (gaussianReal 0 1))
  refine ⟨?_,?_⟩
  · exact Integrable.fintype_prod (f:=fun i (t : ℝ) => t^(e i)) (fun i => hi (e i))
  · exact (integral_fintype_prod_eq_prod (E:=fun _ => ℝ) I
      (fun i t => t^(e i))).trans (prod_congr rfl (fun i _ => hv (e i)))

#print axioms piece_measurable
#print axioms single_prod
end LinearCode.Gauss.Normal