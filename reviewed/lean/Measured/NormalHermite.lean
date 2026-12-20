import NormalDifferentiate
import WickBessel

/- Hermite bound at a fixed centre, directly in terms of the ordered
   partial derivatives of a Gaussian-smoothed vector-valued statistic. -/
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J : Type} [Fintype I] {s : ℝ} {y : I → ℝ} {f : Fn I}
set_option maxHeartbeats 900000

def smoothedAt (s : ℝ) (y : I → ℝ) (f : Fn I) (h : I → ℝ) :=
  ∫ x, f (obs (y+h) s x) ∂law I

def smoothCoeff (s : ℝ) (y : I → ℝ) (f : Fn I) (j : ℕ) (w : Word I j) :=
  along (List.ofFn w) (smoothedAt s y f) 0 / j.factorial

omit [Fintype I] in
lemma obs_meas (y : I → ℝ) (s : ℝ) : Measurable (obs y s) := by
  unfold obs
  exact measurable_pi_lambda _ fun i => measurable_const.add
    (measurable_const.mul (measurable_pi_apply i))

theorem projection_identity (hs : 0 < s) (hm : Measurable f)
    (hi : Integrable (fun x => (f (obs y s x))^2) (law I)) (j : ℕ) (w : Word I j) :
    smoothCoeff s y f j w = projection s (fun x => f (obs y s x)) j w := by
  have eq : smoothedAt s y f = response s (fun x => f (obs y s x)) :=
    response_obs _ hs.ne' _ _
  rw [smoothCoeff,eq]
  exact coefficient_formula s (hm.comp (obs_meas y s)) hi w

variable [Fintype J]
def smoothEnergy (s : ℝ) (y : I → ℝ) (F : J → Fn I) (j : ℕ) :=
  (j.factorial:ℝ) * s^(2*j) * ∑ i, ∑ w, (smoothCoeff s y (F i) j w)^2

/-- The full positive-order Hermite bound, with no loss depending on the
    output dimension, for a real Gaussian shift of standard deviation s. -/
theorem hermite_actual (hs : 0 < s) (F : J → Fn I) (hm : ∀ i, Measurable (F i))
    (hi : ∀ i, Integrable (fun x => (F i (obs y s x))^2) (law I)) (v : J → ℝ) :
    Summable (fun j : ℕ => smoothEnergy s y F (j+1)) ∧
    ∑' j : ℕ, smoothEnergy s y F (j+1) ≤
      ∫ x, ∑ i, (F i (obs y s x) - v i)^2 ∂law I := by
  let g : J → Fn I := fun i x => F i (obs y s x)
  have eq (j : ℕ) : smoothEnergy s y F j = ∑ i, expense s (g i) j := by
    unfold smoothEnergy expense
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show smoothCoeff s y (F i) j = projection s (g i) j from
      funext (projection_identity hs (hm i) (hi i) j)]
  simp only [eq]
  exact vector_bessel_series hs g (fun i => (hm i).comp (obs_meas y s)) hi v

#print axioms projection_identity
#print axioms hermite_actual
end PriorCheck.Wick