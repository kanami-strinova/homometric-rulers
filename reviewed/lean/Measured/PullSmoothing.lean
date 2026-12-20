import TensorPull
import NormalCentered
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s : ℝ} {y : J → ℝ}
set_option maxHeartbeats 1500000

def pulledCost (U : J → I → ℝ) (s : ℝ) (y : J → ℝ) (F : K → Fn J) (j : ℕ) :=
  (j.factorial:ℝ)*s^(2*j)*∑ i, ∑ w : Word I j,
    (pullTensor U (smoothCoeff s y (F i) j) w)^2

/-- Real Taylor expansion after composition with the input map, with the
    same coefficient array as in the dimension-free squared-risk bound. -/
theorem pulled_series (hs : 0 < s) (U : J → I → ℝ) {f : Fn J} (hm : Measurable f)
    (hi : Integrable (fun x => (f (obs y s x))^2) (law J)) (h : I → ℝ) :
    let u := fun a => ∑ b, U a b * h b
    let term := fun j => ∑ w : Word I j,
      pullTensor U (smoothCoeff s y f j) w * ∏ k, h (w k)
    HasSum term (smoothedAt s y f u) ∧ Summable (fun j => |term j|) := by
  intro u term
  have eq : term = seriesTerm (smoothedAt s y f) u := by
    funext j
    exact pull_evaluate U (smoothCoeff s y f j) h
  rw [eq]
  exact (smoothing_series hs y hm hi u).2

theorem pulled_hermite {U : J → I → ℝ} (hu : ContractiveRows U) (hs : 0 < s)
    (F : K → Fn J) (hm : ∀ i, Measurable (F i))
    (hi : ∀ i, Integrable (fun x => (F i (obs y s x))^2) (law J)) (v : K → ℝ) :
    Summable (fun j : ℕ => pulledCost U s y F (j+1)) ∧
    (∑ i, (smoothedAt s y (F i) 0 - v i)^2) +
      (∑' j : ℕ, pulledCost U s y F (j+1)) ≤
        ∫ x, ∑ i, (F i (obs y s x)-v i)^2 ∂law J := by
  have b (j : ℕ) : pulledCost U s y F (j+1) ≤ smoothEnergy s y F (j+1) := by
    unfold pulledCost smoothEnergy
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ => pull_bound hu (smoothCoeff s y (F i) (j+1)))) (by positivity)
  have a := (hermite_actual hs F hm hi v).1
  have pos (j : ℕ) : 0 ≤ pulledCost U s y F (j+1) := by
    unfold pulledCost
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have c : Summable (fun j : ℕ => pulledCost U s y F (j+1)) :=
    Summable.of_nonneg_of_le pos b a
  refine ⟨c,?_⟩
  apply le_trans _ (centered_hermite hs F hm hi v)
  exact add_le_add le_rfl (c.tsum_le_tsum b a)

#print axioms pulled_series
#print axioms pulled_hermite
end PriorCheck.Wick