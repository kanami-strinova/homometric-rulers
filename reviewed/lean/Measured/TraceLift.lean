import GramJet
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PriorCheck.TraceGram
open Gram
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 900000

/-- On a countable sequence of parameters, representatives can be compared
    simultaneously. No common exceptional set for uncountably many t is used. -/
lemma pass_zero {f : ℝ → Lp ℝ 2 μ} {g : ℝ → Ω → ℝ}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)))
    (hg : ∀ x, ContinuousAt (fun t => g t x) 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), ⇑(f t) =ᵐ[μ] g t) :
    ⇑(f 0) =ᵐ[μ] g 0 := by
  obtain ⟨u,hu,e⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae'
  obtain ⟨N,hn⟩ := eventually_atTop.1 (hu.eventually h)
  have eq : ∀ᵐ x ∂μ, ∀ n : ℕ, N ≤ n → f (u n) x = g (u n) x := by
    apply ae_all_iff.mpr
    intro n
    by_cases a : N ≤ n
    · exact (hn n a).mono fun _ b _ => b
    · exact ae_of_all _ fun _ q => (a q).elim
  filter_upwards [e,eq] with x hx he
  exact tendsto_nhds_unique_of_eventuallyEq hx
    ((hg x).tendsto.comp (hu.mono_right nhdsWithin_le_nhds))
    ((eventually_ge_atTop N).mono (fun i hi => he i hi))

lemma pass_step {f : ℝ → Lp ℝ 2 μ} {g : ℝ → Ω → ℝ} {K : ℂ → ℂ}
    (hf : paired f f K) (hk : AnalyticAt ℂ K 0)
    (hg : ∀ x, AnalyticAt ℝ (fun t => g t x) 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ⇑(f t) =ᵐ[μ] g t) :
    ∀ᶠ t in 𝓝 (0:ℝ), ⇑(dslope f 0 t) =ᵐ[μ] fun x => dslope (fun u => g u x) 0 t := by
  have b : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      ⇑(dslope f 0 t) =ᵐ[μ] fun x => dslope (fun u => g u x) 0 t := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t a ht
    have ne : t ≠ 0 := ht
    simp only [dslope_of_ne _ ne,slope_def_module,sub_zero]
    filter_upwards [Lp.coeFn_smul t⁻¹ (f t-f 0),Lp.coeFn_sub (f t) (f 0),
      a,h.self_of_nhds] with x h1 h2 r s
    rw [h1,Pi.smul_apply,h2,Pi.sub_apply,r,s]
  have d : Tendsto (dslope f 0) (𝓝[≠] 0) (𝓝 (dslope f 0 0)) :=
    (slope_limit hf hk).congr' ((show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).mono
      (fun t ht => (dslope_of_ne f (show t ≠ 0 from ht)).symm))
  have z := pass_zero (g:=fun t x => dslope (fun u => g u x) 0 t)
    d (fun x => continuousAt_dslope_same.mpr (hg x).differentiableAt) b
  exact eventually_nhdsWithin_iff.mp b |>.mono fun t e => by
    by_cases ht : t = 0
    · subst t; exact z
    · exact e ht

#print axioms pass_step
end PriorCheck.TraceGram