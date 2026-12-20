import GramExtend
open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace PriorCheck.Gram
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → E} {K U V : ℂ → ℂ}

def jet (f : ℝ → E) : ℕ → E
  | 0 => f 0
  | n+1 => jet (dslope f 0) n

lemma coeff_dslope (hk : AnalyticAt ℂ K 0) (n : ℕ) :
    iteratedDeriv n (dslope K 0) 0 / n.factorial =
      iteratedDeriv (n+1) K 0 / (n+1).factorial := by
  have he : K = fun z => K 0 + z * dslope K 0 z := by
    funext z
    have ht := sub_smul_dslope K 0 z
    rw [sub_zero,smul_eq_mul] at ht
    rw [ht,add_sub_cancel]
  have ht : iteratedDeriv (n+1) K 0 =
      (↑(n+1 : ℕ) : ℂ) * iteratedDeriv n (dslope K 0) 0 := by
    conv_lhs => rw [he]
    rw [iteratedDeriv_const_add (f:=fun z => z * dslope K 0 z) (Nat.succ_pos n),
        iterated_shift n (anShift hk)]
  rw [ht,Nat.factorial_succ,Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

variable [CompleteSpace E]

lemma eval_step (hf : paired f f U) (hu : AnalyticAt ℂ U 0)
    (hk : AnalyticAt ℂ K 0) {y : E} (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪f t, y⟫_ℝ = (K t).re) :
    ∀ᶠ t : ℝ in 𝓝 0, ⟪dslope f 0 t, y⟫_ℝ = (dslope K 0 t).re := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
      ⟪slope f 0 t, y⟫_ℝ = (dslope K 0 t).re := by
    filter_upwards [h] with t ht hn
    rw [dslope_of_ne K (by exact_mod_cast hn : (t : ℂ) ≠ 0)]
    simp only [slope_def_module,sub_zero,real_inner_smul_left,inner_sub_left,ht,
      h.self_of_nhds,Complex.ofReal_zero,smul_eq_mul,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,sub_zero]
  filter_upwards [he.eventually_nhds, (Complex.continuous_ofReal.continuousAt
    (x:=(0:ℝ))).tendsto.eventually (by simpa using (anShift hk).eventually_analyticAt :
      ∀ᶠ z in 𝓝 ((0:ℝ):ℂ), AnalyticAt ℂ (dslope K 0) z)] with t ht hc
  obtain ⟨l,hl,al,nl,tl⟩ := approaching hf hu t
  refine tendsto_nhds_unique_of_eventuallyEq
    (tl.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=y)))
    (Complex.continuous_re.continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.tendsto t).mono_left al))) ?_
  filter_upwards [al ht,nl] with r hr hn
  exact hr hn

theorem jet_eval (hf : paired f f U) (hu : AnalyticAt ℂ U 0)
    (hk : AnalyticAt ℂ K 0) {y : E} (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪f t, y⟫_ℝ = (K t).re)
    (n : ℕ) : ⟪jet f n, y⟫_ℝ = (iteratedDeriv n K 0 / n.factorial).re := by
  induction n generalizing f U K with
  | zero => simpa [jet] using h.self_of_nhds
  | succ n ih =>
    rw [jet,ih (hf.shift hu hf hu hf hu) (anShift hu) (anShift hk) (eval_step hf hu hk h),
      coeff_dslope hk]

lemma jet_zero (hf : paired f f U) (hu : AnalyticAt ℂ U 0)
    (h : paired f g K) (n : ℕ) : ⟪jet f (n+1),g 0⟫_ℝ = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ⟪f t,g 0⟫_ℝ = ((fun _ : ℂ => K 0) t).re := by
    have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    simpa using ht.eventually h
  rw [jet_eval hf hu analyticAt_const he]
  have hz : iteratedDeriv n (fun _ : ℂ => (0:ℂ)) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ',show deriv (fun _ : ℂ => (0:ℂ)) = (fun _ => 0) from
        funext fun x => by simp]
      exact ih
  simp [iteratedDeriv_succ',hz]

theorem jet_pair (hf : paired f f U) (hu : AnalyticAt ℂ U 0)
    (hg : paired g g V) (hv : AnalyticAt ℂ V 0) (h : paired f g K)
    (hk : AnalyticAt ℂ K 0) (m n : ℕ) :
    ⟪jet f m, jet g n⟫_ℝ = if m = n then (iteratedDeriv n K 0 / n.factorial).re else 0 := by
  induction m generalizing f g U V K n with
  | zero =>
    cases n with
    | zero => simpa [jet] using (Filter.Eventually.self_of_nhds h)
    | succ n =>
      have hs : paired g f K := by
        have ht : Tendsto Prod.swap (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 ((0:ℝ),(0:ℝ))) :=
          continuous_swap.tendsto _
        filter_upwards [ht.eventually h] with p hp
        rw [real_inner_comm]
        simpa [mul_comm] using hp
      rw [jet,real_inner_comm,jet_zero hg hv hs]
      simp
  | succ m ih =>
    cases n with
    | zero =>
      rw [show jet g 0 = g 0 from rfl,jet_zero hf hu h]
      simp
    | succ n =>
      rw [jet,jet,ih (hf.shift hu hf hu hf hu) (anShift hu)
        (hg.shift hv hg hv hg hv) (anShift hv) (h.shift hk hf hu hg hv) (anShift hk),
        coeff_dslope hk]
      simp

#print axioms jet_eval
#print axioms jet_pair
end PriorCheck.Gram