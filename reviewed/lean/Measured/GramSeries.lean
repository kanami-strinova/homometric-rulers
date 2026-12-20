import GramScaling
open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace PriorCheck.Gram
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → E} {K U V : ℂ → ℂ}

open Finset

lemma orthogonal_sum {v : ℕ → E} {x : E} {d : ℕ → ℝ}
    (hd : HasSum d (‖x‖ ^ 2))
    (h : ∀ m n, ⟪v m,v n⟫_ℝ = if m=n then d n else 0)
    (hx : ∀ n, ⟪v n,x⟫_ℝ = d n) : HasSum v x := by
  have e (s : Finset ℕ) : dist (∑ i ∈ s, v i) x ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, d i := by
    have hs : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, d i := by
      rw [← real_inner_self_eq_norm_sq,inner_sum]
      refine sum_congr rfl (fun n hn => ?_)
      rw [sum_inner]
      simp only [h,sum_ite_eq',hn,if_true]
    rw [dist_eq_norm,norm_sub_sq_real,hs,sum_inner]
    simp_rw [hx]
    ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, d i) atTop (𝓝 (‖x‖ ^ 2)) at hd
  have he := ((show Tendsto (fun _ : Finset ℕ => ‖x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2))
    from tendsto_const_nhds).sub hd).sqrt
  rw [sub_self,Real.sqrt_zero] at he
  refine he.congr (fun s => ?_)
  rw [← e,Real.sqrt_sq dist_nonneg]

variable [CompleteSpace E]

theorem jet_hasSum (hf : paired f f U) (hu : AnalyticAt ℂ U 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasSum (fun n : ℕ => t ^ n • jet f n) (f t) := by
  have ht : Tendsto (fun t : ℝ => (t,t)) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_id).tendsto 0
  filter_upwards [ht.eventually hf, (arg_tends.comp ht).eventually (scalar_series hu),
    jet_response hf hu hf hu] with t h0 h1 h2
  let d := fun n : ℕ => t ^ n * t ^ n * (iteratedDeriv n U 0 / n.factorial).re
  have hd : HasSum d (‖f t‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq,h0]
    convert Complex.hasSum_re h1 using 1
    funext n
    simp only [d,Function.comp_apply,mul_pow,← Complex.ofReal_pow,← Complex.ofReal_mul]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine orthogonal_sum hd ?_ ?_
  · intro m n
    rw [real_inner_smul_left,real_inner_smul_right,jet_pair hf hu hf hu hf hu]
    split
    · subst m; exact (mul_assoc _ _ _).symm
    · simp
  · intro n
    rw [real_inner_smul_left,h2]
    exact (mul_assoc _ _ _).symm

#print axioms jet_hasSum
end PriorCheck.Gram