import WickConvolution
import NormalDifferentiate
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {f : Fn I}
set_option maxHeartbeats 800000

lemma term_rescale (s : ℝ) (f : Fn I) (h : I → ℝ) (j : ℕ) :
    translatedTerm 1 f (fun i => h i/s) j = translatedTerm s f h j := by
  unfold translatedTerm
  refine sum_congr rfl fun w _ => ?_
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  simp only [projection,one_pow,mul_one,div_eq_mul_inv,mul_inv]
  ring

theorem tensor_series (s : ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) (h : I → ℝ) :
    HasSum (translatedTerm s f h) (response s f h) := by
  exact (translate_sum (fun i => h i/s) hm hi).congr_fun
    (fun j => (term_rescale s f h j).symm)

def seriesTerm (F : Fn I) (h : I → ℝ) (j : ℕ) :=
  ∑ w : Word I j, (along (List.ofFn w) F 0 / j.factorial) * ∏ k, h (w k)

theorem actual_series (s : ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) (h : I → ℝ) :
    HasSum (seriesTerm (response s f) h) (response s f h) := by
  refine (tensor_series s hm hi h).congr_fun fun j => ?_
  simp only [seriesTerm,translatedTerm,coefficient_formula s hm hi,projection]

/-- One-centre square integrability suffices for an absolutely convergent
    Taylor expansion at every real displacement. The tensors are the actual
    iterated derivatives divided by j!, with no polynomial assumption on f. -/
theorem smoothing_series {s : ℝ} (hs : 0 < s) (y : I → ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f (obs y s x))^2) (law I)) (h : I → ℝ) :
    let F : Fn I := fun z => ∫ x, f (obs (y+z) s x) ∂law I
    Integrable (fun x => f (obs (y+h) s x)) (law I) ∧
    HasSum (seriesTerm F h) (F h) ∧ Summable (fun j => |seriesTerm F h j|) := by
  intro F
  let g := fun x => f (obs y s x)
  have mg : Measurable g := hm.comp (measurable_pi_lambda _ (fun i =>
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))))
  have u : HasSum (seriesTerm F h) (F h) := by
    have eqF : F = response s g := response_obs s hs.ne' y f
    rw [eqF]
    exact actual_series s mg hi h
  refine ⟨?_,u,u.summable.abs⟩
  let D := fun i => h i/s
  have e : (fun x => f (obs (y+h) s x)) = fun x => g (x+D) := by
    funext x
    unfold g
    congr 1
    funext i
    simp only [obs,Pi.add_apply,D]
    field_simp
    ring
  rw [e]
  exact (Shift.shift_integrable D g mg).mpr (tilt_prod D mg hi)

#print axioms actual_series
#print axioms smoothing_series
end PriorCheck.Wick