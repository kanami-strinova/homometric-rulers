import Conservative
import ProductLaw
import OneFunctional
import ScalarApprox
namespace LinearCode.Gauss
open LinearCode.Law

/-- A positive polynomial-dominating functional exists in every finite
dimension. This assertion makes no identification with a concrete integral. -/
theorem product_exists (I : Type) [Fintype I] :
    ∃ E : Fn I → ℝ, ProductMoments E :=
  product_of_one I (one_of_moments Approx.moments)

/-- Uniform strict separation on a nonempty class. The first benchmark
uses finite uniform adversaries. The second requires actual finite-comparison
rules whose caps hold for every product-moment functional. -/
theorem uniform_separation (C : ℝ) (hc : 0 ≤ C) :
    ∃ L : ℕ, ∀ j n : ℕ, 0 < n → 16*L^2*n ≤ j*j →
      ∃ (k r : ℕ) (t s : ℝ), k+r = j ∧ FloorChoice j n r ∧
        0 < t ∧ t^2*2^r = dim k r-2 ∧ 0 < s ∧ s^2 = 2^r ∧
        Hard k r n t ∧ Comparison k r n t s ∧
        (∃ E : Fn (Fin n × Coord k r) → ℝ, ProductMoments E) ∧
        (∀ E : Fn (Fin n × Coord k r) → ℝ, ProductMoments E →
          maxRisk k r n t E ≤ strictMax k r n t) ∧
        C * strictMax k r n t < meanRisk k r n t := by
  obtain ⟨L,h⟩ := strict_diverges (C+1) (by linarith)
  refine ⟨L,fun j n hn hb => ?_⟩
  obtain ⟨k,r,t,s,eq,fl,ht,et,hs,es,f,g,sep,_⟩ := h j n hn hb
  refine ⟨k,r,t,s,eq,fl,ht,et,hs,es,f,g,product_exists _,?_,?_⟩
  · intro E he
    exact max_le_max (strict_ge ⟨_,strict_cap g hs false⟩ he)
      (strict_ge ⟨_,strict_cap g hs true⟩ he)
  · have pos : 0 < meanRisk k r n t := lt_of_lt_of_le (by positivity) (mean_bound f g)
    by_cases b : 0 < strictMax k r n t
    · linarith
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt b)) pos

#print axioms product_exists
#print axioms uniform_separation
end LinearCode.Gauss