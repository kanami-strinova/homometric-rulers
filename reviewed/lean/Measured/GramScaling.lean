import GramJet
import Mathlib.Analysis.Complex.TaylorSeries
open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace PriorCheck.Gram
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → E} {K U V : ℂ → ℂ}

lemma anScale (hk : AnalyticAt ℂ K 0) (t : ℂ) : AnalyticAt ℂ (fun z => K (z*t)) 0 := by
  have hk' : AnalyticAt ℂ K ((0:ℂ)*t) := by simpa using hk
  exact hk'.comp (f:=fun z => z * t) (analyticAt_id.mul analyticAt_const)

lemma derivative_scale (hk : AnalyticAt ℂ K 0) (t : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => K (z*t)) 0 = t ^ n * iteratedDeriv n K 0 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    have ht : Tendsto (fun z : ℂ => z*t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.mul continuous_const : Continuous (fun z : ℂ => z*t)).tendsto 0
    have hd : deriv (fun z => K (z*t)) =ᶠ[𝓝 0] (fun z => t * deriv K (z*t)) := by
      filter_upwards [ht.eventually hk.eventually_analyticAt] with z hz
      simpa [Function.comp_def,mul_comm t] using
        (hz.differentiableAt.hasDerivAt.comp (h:=fun z => z*t) z
          ((hasDerivAt_id' z).mul_const t)).deriv
    rw [iteratedDeriv_succ',hd.iteratedDeriv_eq n,
      iteratedDeriv_const_mul (anScale hk.deriv t).contDiffAt,
      ih hk.deriv,iteratedDeriv_succ',pow_succ',mul_assoc]

lemma scalar_series (hk : AnalyticAt ℂ K 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum
      (fun n : ℕ => z ^ n * (iteratedDeriv n K 0 / n.factorial)) (K z) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hk.eventually_analyticAt
  have hd : DifferentiableOn ℂ K (Metric.ball 0 r) :=
    fun _ h => (he h).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  convert Complex.hasSum_taylorSeries_on_ball hd hz using 1
  funext n
  simp only [smul_eq_mul,sub_zero,div_eq_mul_inv]
  ring

variable [CompleteSpace E]

theorem jet_response (hf : paired f f U) (hu : AnalyticAt ℂ U 0)
    (h : paired f g K) (hk : AnalyticAt ℂ K 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ, ⟪jet f n, g t⟫_ℝ =
      t ^ n * (iteratedDeriv n K 0 / n.factorial).re := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  unfold paired at h
  filter_upwards [ht.eventually h.eventually_nhds] with t h0 n
  have hp : Tendsto (fun s : ℝ => (s,t)) (𝓝 0) (𝓝 (0,t)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  rw [jet_eval hf hu (anScale hk t) (hp.eventually h0),derivative_scale hk t,
    mul_div_assoc,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

#print axioms jet_response
#print axioms scalar_series
end PriorCheck.Gram