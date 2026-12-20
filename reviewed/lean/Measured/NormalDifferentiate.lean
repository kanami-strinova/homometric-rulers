import NormalDomination
import NormalCoefficients
open Finset Classical MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Shift
variable {I : Type} [Fintype I]
set_option maxHeartbeats 900000

def jetMean (s : ℝ) (f : Fn I) (a : Idx I) (h : I → ℝ) :=
  ∫ x, integrand s f a h x ∂(γ I)

omit [Fintype I] in
lemma local_box (h : I → ℝ) (i : I) {t : ℝ} (ht : t ∈ Metric.ball (h i) 1) :
    ∀ k, |Function.update h i t k| ≤ |h k| + 1 := by
  intro k
  by_cases e : k=i
  · subst k
    rw [Function.update_self]
    rw [Metric.mem_ball,Real.dist_eq] at ht
    linarith [abs_sub_abs_le_abs_sub t (h i)]
  · rw [Function.update_of_ne e]
    exact le_add_of_nonneg_right zero_le_one

lemma mean_deriv (s : ℝ) {f : Fn I} (hf : Measurable f)
    (hs : Integrable (fun x => f x ^ 2) (γ I)) (a : Idx I) (i : I) (h : I → ℝ) :
    HasDerivAt (fun t => jetMean s f a (Function.update h i t))
      (jetMean s f (bump i a) h) (h i) := by
  let F := fun t => integrand s f a (Function.update h i t)
  let G := fun t => integrand s f (bump i a) (Function.update h i t)
  obtain ⟨b,hb,bd⟩ := product_bound s hs (bump i a) h
  have d : HasDerivAt (fun t => ∫ x, F t x ∂γ I) (∫ x, G (h i) x ∂γ I) (h i) := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (bound := b) (μ := γ I) (by norm_num : (0:ℝ) < 1) ?_ ?_ ?_ ?_ hb ?_).2
    · exact Eventually.of_forall (fun _ => (product_meas s hf a _).aestronglyMeasurable)
    · exact product_int s hf hs a _
    · exact (product_meas s hf (bump i a) _).aestronglyMeasurable
    · exact ae_of_all _ fun x t ht => bd _ (local_box h i ht) x
    · exact ae_of_all _ fun x t _ => (axis_jet i s x a h t).mul_const (f x)
  simpa only [G,Function.update_eq_self] using d

def response (s : ℝ) (f : Fn I) (h : I → ℝ) :=
  ∫ x, f (x + fun i => h i/s) ∂γ I

theorem derivatives_integral (s : ℝ) {f : Fn I} (hf : Measurable f)
    (hs : Integrable (fun x => f x ^ 2) (γ I)) (l : List I) :
    along l (response s f) = jetMean s f (counts l) := by
  induction l with
  | nil =>
    funext h
    rw [along,response,shift_integral _ _ hf]
    simp [L,jetMean,integrand,jetP,scaled,jet,counts,W]
  | cons i l ih =>
    rw [along,ih]
    have e : counts (i::l) = bump i (counts l) := by
      funext j
      by_cases h : j=i <;> simp [counts,bump,List.count_cons,h,Ne.symm]
    rw [e]
    funext h
    exact (mean_deriv s hf hs _ i h).deriv

theorem coefficient_formula (s : ℝ) {f : Fn I} (hf : Measurable f)
    (hs : Integrable (fun x => f x ^ 2) (γ I)) {j : ℕ} (w : Word I j) :
    along (List.ofFn w) (response s f) 0 / j.factorial =
      coeffW (hist w) f / (j.factorial * s^j) := by
  rw [derivatives_integral s hf hs,jetMean,integral_coefficient,← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [integrand,mixed,mul_comm (f x)]

theorem response_obs (s : ℝ) (hs : s ≠ 0) (y : I → ℝ) (f : Fn I) :
    (fun h => ∫ x, f (obs (y+h) s x) ∂γ I) =
    response s (fun x => f (obs y s x)) := by
  funext h
  unfold response
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  congr 1
  funext i
  simp only [obs,Pi.add_apply]
  field_simp
  ring

#print axioms derivatives_integral
#print axioms coefficient_formula
#print axioms response_obs
end PriorCheck.Wick