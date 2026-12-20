import GramSlope
import Mathlib.Analysis.Complex.RemovableSingularity
open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace PriorCheck.Gram
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → E} {K U V : ℂ → ℂ}

lemma anShift (hk : AnalyticAt ℂ K 0) : AnalyticAt ℂ (dslope K 0) 0 := by
  let S := {z : ℂ | AnalyticAt ℂ K z}
  have hs : S ∈ 𝓝 (0 : ℂ) := hk.eventually_analyticAt
  exact ((Complex.differentiableOn_dslope hs).mpr
    (show DifferentiableOn ℂ K S from fun _ h => AnalyticAt.differentiableAt h
      |>.differentiableWithinAt)).analyticAt hs

variable [CompleteSpace E]

lemma slope_limit (h : paired f f U) (hu : AnalyticAt ℂ U 0) :
    Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 (dslope f 0 0)) := by
  obtain ⟨x,hx⟩ := CompleteSpace.complete (h.slope_cauchy (anShift hu).continuousAt)
  have hd : HasDerivAt f x 0 := hasDerivAt_iff_tendsto_slope.mpr hx
  rw [dslope_same,hd.deriv]
  exact hx

lemma approaching (h : paired f f U) (hu : AnalyticAt ℂ U 0) (x : ℝ) :
    ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 x ∧ (∀ᶠ t in l, t ≠ 0) ∧
      Tendsto (slope f 0) l (𝓝 (dslope f 0 x)) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨𝓝[≠] 0, inferInstance, nhdsWithin_le_nhds, self_mem_nhdsWithin, slope_limit h hu⟩
  · refine ⟨pure x,inferInstance,pure_le_nhds x,by simpa using hx,?_⟩
    rw [dslope_of_ne _ hx]
    exact (tendsto_pure_nhds _ _)

theorem paired.shift (h : paired f g K) (hk : AnalyticAt ℂ K 0)
    (hf : paired f f U) (hu : AnalyticAt ℂ U 0) (hg : paired g g V) (hv : AnalyticAt ℂ V 0) :
    paired (dslope f 0) (dslope g 0) (dslope K 0) := by
  unfold paired
  filter_upwards [h.punctured.eventually_nhds,arg_tends.eventually
    (anShift hk).eventually_analyticAt] with p hp hc
  obtain ⟨l,hl,al,nl,tl⟩ := approaching hf hu p.1
  obtain ⟨r,hr,ar,nr,tr⟩ := approaching hg hv p.2
  have hpair : Tendsto id (l ×ˢ r) (𝓝 p) := (tendsto_fst.mono_right al).prodMk_nhds
    (tendsto_snd.mono_right ar)
  have ht : Tendsto (fun q : ℝ × ℝ => ⟪slope f 0 q.1,slope g 0 q.2⟫_ℝ) (l ×ˢ r)
      (𝓝 ⟪dslope f 0 p.1,dslope g 0 p.2⟫_ℝ) :=
    (tl.comp tendsto_fst).inner (tr.comp tendsto_snd)
  refine tendsto_nhds_unique_of_eventuallyEq ht
    (Complex.continuous_re.continuousAt.tendsto.comp
      (hc.continuousAt.tendsto.comp ((mul_arg.tendsto p).comp hpair))) ?_
  filter_upwards [hpair.eventually hp,tendsto_fst.eventually nl,tendsto_snd.eventually nr]
    with q he h1 h2
  exact he h1 h2

#print axioms paired.shift
end PriorCheck.Gram