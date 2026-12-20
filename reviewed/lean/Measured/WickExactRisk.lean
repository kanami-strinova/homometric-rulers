import WickParseval
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J : Type} [Fintype I] [Fintype J] {s : ℝ}
set_option maxHeartbeats 1200000

def jetEnergy (Q : (I → ℝ) → J → ℝ) (y : I → ℝ) (s : ℝ) (j : ℕ) :=
  (j.factorial:ℝ) * s^(2*j) * ∑ i, ∑ w : Word I j,
    (along (List.ofFn w) (fun h => Q (y+h) i) 0 / j.factorial)^2

/-- A single measurable polynomial statistic, unbiased at every centre.
    At every target its risk equals squared bias plus the series of
    squared partial derivatives in exactly the forward Hermite weights. -/
theorem inverse_exact_risk (hs : 0 < s) (Q : (I → ℝ) → J → ℝ)
    (q : ∀ i, Poly (fun y => Q y i)) :
    ∃ T : (I → ℝ) → J → ℝ, Measurable T ∧ (∀ i, Poly (fun x => T x i)) ∧
      ∀ y, (∀ i, Integrable (fun x => T (obs y s x) i) (law I) ∧
        (∫ x, T (obs y s x) i ∂law I) = Q y i) ∧
        Summable (fun j : ℕ => jetEnergy Q y s (j+1)) ∧
        ∀ v : J → ℝ, Integrable (fun x => ∑ i, (T (obs y s x) i-v i)^2) (law I) ∧
          (∫ x, ∑ i, (T (obs y s x) i-v i)^2 ∂law I) =
            (∑ i, (Q y i-v i)^2) + ∑' j : ℕ, jetEnergy Q y s (j+1) := by
  obtain ⟨T,mt,pt,base⟩ := gaussian_inverse hs Q q
  refine ⟨T,mt,pt,fun y => ?_⟩
  let g (i : J) x := T (obs y s x) i
  have p (i : J) : Poly (g i) := poly_obs (pt i) y s
  have m (i : J) : expectation (g i) = Q y i := ((base y).1 i).2
  have e (j : ℕ) : jetEnergy Q y s j = ∑ i, expense s (g i) j := by
    unfold jetEnergy expense
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : (fun h => Q (y+h) i) = smoothedAt s y (fun z => T z i) :=
      funext fun h => ((base (y+h)).1 i).2.symm
    rw [he]
    congr 1
    exact sum_congr rfl fun w _ => congrArg (· ^ 2)
      (projection_identity hs (measurable_poly (pt i)) (poly_int ((p i).pow 2)) j w)
  have u : ∀ i ∈ univ, Summable (fun j : ℕ => expense s (g i) (j+1)) :=
    fun i _ => (poly_parseval hs (p i)).1
  simp only [e]
  refine ⟨(base y).1,summable_sum u,fun v => ?_⟩
  have a (i : J) := (sub_poly (p i) (.const (v i))).pow 2
  let F := fun (i : J) x => (g i x - v i)^2
  refine ⟨poly_int (poly_sum univ F a),?_⟩
  apply Eq.trans (sum_E (law_moments I) univ F a)
  rw [Summable.tsum_finsetSum u,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have eq := (poly_parseval hs (p i)).2
  rw [m i] at eq
  exact (bias_variance (p i) (m i) (v i)).trans (congrArg ((Q y i-v i)^2 + ·) eq)

#print axioms inverse_exact_risk
end PriorCheck.Wick