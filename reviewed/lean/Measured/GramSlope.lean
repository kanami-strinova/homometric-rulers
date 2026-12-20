import GramTrace
open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace PriorCheck.Gram
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → E} {K U V : ℂ → ℂ}

def paired (f g : ℝ → E) (K : ℂ → ℂ) :=
  ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ⟪f p.1, g p.2⟫_ℝ = (K ((p.1 : ℂ) * p.2)).re

lemma mul_arg : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * p.2) := by fun_prop

lemma arg_tends : Tendsto (fun p : ℝ × ℝ => (p.1 : ℂ) * p.2) (𝓝 (0,0)) (𝓝 0) := by
  simpa using mul_arg.tendsto (0,0)

lemma paired.punctured (h : paired f g K) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), p.1 ≠ 0 → p.2 ≠ 0 →
      ⟪slope f 0 p.1,slope g 0 p.2⟫_ℝ = (dslope K 0 ((p.1 : ℂ) * p.2)).re := by
  unfold paired at h
  have h1 : Tendsto (fun p : ℝ × ℝ => (p.1,(0:ℝ))) (𝓝 (0,0)) (𝓝 (0,0)) :=
    (continuous_fst.prodMk continuous_const).tendsto (0,0)
  have h2 : Tendsto (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    (continuous_const.prodMk continuous_snd).tendsto (0,0)
  filter_upwards [h,h1.eventually h,h2.eventually h] with p a b c hx hy
  have hxy : (p.1 : ℂ) * p.2 ≠ 0 := mul_ne_zero (by exact_mod_cast hx) (by exact_mod_cast hy)
  rw [dslope_of_ne _ hxy]
  simp only [slope_def_module,sub_zero,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,a,b,c,h.self_of_nhds,Complex.ofReal_zero,zero_mul,mul_zero,
    smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_re,inv_mul_eq_div]
  ring

lemma paired.slope_cauchy (h : paired f f K) (hk : ContinuousAt (dslope K 0) 0) :
    Cauchy (map (slope f 0) (𝓝[≠] 0)) := by
  rw [cauchy_map_iff,tendsto_uniformity_iff_dist_tendsto_zero]
  refine ⟨inferInstance,?_⟩
  let P := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝[≠] (0:ℝ))
  let d := slope f 0
  let c := (dslope K 0 0).re
  have innerlim (x y : ℝ × ℝ → ℝ) (hx : Tendsto x P (𝓝[≠] 0)) (hy : Tendsto y P (𝓝[≠] 0)) :
      Tendsto (fun p => ⟪d (x p), d (y p)⟫_ℝ) P (𝓝 c) := by
    have ht := (hx.mono_right nhdsWithin_le_nhds).prodMk_nhds
      (hy.mono_right nhdsWithin_le_nhds)
    refine (Complex.continuous_re.continuousAt.tendsto.comp
      (hk.tendsto.comp (arg_tends.comp ht))).congr' ?_
    filter_upwards [ht.eventually h.punctured,hx.eventually self_mem_nhdsWithin,
      hy.eventually self_mem_nhdsWithin] with p r s t
    exact (r s t).symm
  have a := innerlim _ _ tendsto_fst tendsto_fst
  have b := innerlim _ _ tendsto_fst tendsto_snd
  have e := innerlim _ _ tendsto_snd tendsto_snd
  have r := ((a.sub (b.const_mul 2)).add e).sqrt
  rw [show c - 2 * c + c = 0 by ring,Real.sqrt_zero] at r
  refine r.congr fun p => ?_
  simp only [real_inner_self_eq_norm_sq,dist_eq_norm]
  rw [← norm_sub_sq_real,Real.sqrt_sq (norm_nonneg _)]

#print axioms paired.slope_cauchy
end PriorCheck.Gram