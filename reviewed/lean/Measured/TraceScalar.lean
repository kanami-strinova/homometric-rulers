import TraceLikelihood
open Filter
open scoped Topology
noncomputable section
namespace PriorCheck.TraceGram
lemma real_shift (n : ℕ) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    iteratedDeriv (n+1) (fun z => z * f z) 0 =
      (↑(n+1 : ℕ) : ℝ) * iteratedDeriv n f 0 := by
  have eq (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) : deriv (fun z => z * f z) =ᶠ[𝓝 0] f + (fun z => z * deriv f z) := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    simpa only [Pi.add_apply,one_mul] using
      ((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).deriv
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_succ',(eq f hf).iteratedDeriv_eq 0]
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ',(eq f hf).iteratedDeriv_eq (n+1),
      iteratedDeriv_add hf.contDiffAt
      (show AnalyticAt ℝ (fun z => z * deriv f z) 0 from analyticAt_id.mul hf.deriv).contDiffAt,
      ih hf.deriv,iteratedDeriv_succ']
    push_cast
    ring


lemma real_an {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) : AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

lemma real_coeff {K : ℝ → ℝ} (hk : AnalyticAt ℝ K 0) (n : ℕ) :
    iteratedDeriv n (dslope K 0) 0 / n.factorial =
      iteratedDeriv (n+1) K 0 / (n+1).factorial := by
  have he : K = fun z => K 0 + z * dslope K 0 z := by
    funext z
    have ht := sub_smul_dslope K 0 z
    rw [sub_zero,smul_eq_mul] at ht
    rw [ht,add_sub_cancel]
  have ht : iteratedDeriv (n+1) K 0 =
      (↑(n+1 : ℕ) : ℝ) * iteratedDeriv n (dslope K 0) 0 := by
    conv_lhs => rw [he]
    rw [iteratedDeriv_const_add (f:=fun z => z * dslope K 0 z) (Nat.succ_pos n),
        real_shift n (real_an hk)]
  rw [ht,Nat.factorial_succ,Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]


#print axioms real_coeff
end PriorCheck.TraceGram