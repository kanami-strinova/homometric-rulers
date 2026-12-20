import SpectrumForms

namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {a m : ℕ}

/-- Solve on the actual retained range. The witness is assembled in the same
    range by inverting precisely its nonzero eigenvalues. -/
theorem inverse_form (hm : 0 < m) (hma : m < a) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (rawOp false m)) :
    ∃ g ∈ LinearMap.range (rawOp false m : Module.End ℂ (Tensor S D)),
      applyKernel (gram a) g = f ∧
        (⟪f,g⟫_ℂ).re ≤ (Fintype.card S).factorial / ((a:ℝ) - m)^Fintype.card S * ‖f‖^2 := by
  obtain ⟨s,u,hu,hn,rfl⟩ := resolve_range hm hf
  have hpos : 0 < (a:ℝ) - m := sub_pos.mpr (by exact_mod_cast hma)
  have hl (i) (hi : i ∈ s) :
      ((a:ℝ) - m)^Fintype.card S / (Fintype.card S).factorial ≤ eigenGram a i.val :=
    (lower_gram hm hma.le (hu i) (hn i hi)
      ((keeps_iff false hm (hu i) (hn i hi)).mp i.property)).1
  refine ⟨∑ i ∈ s, (((eigenGram a i.val)⁻¹ : ℝ):ℂ) • u i,?_,?_,?_⟩
  · rw [range_joint false hm]
    apply Submodule.sum_mem
    intro i _
    have hle : (joint i.val : Submodule ℂ (Tensor S D)) ≤
        ⨆ χ : S → ℂ, ⨆ _ : keeps false m χ, (joint χ : Submodule ℂ (Tensor S D)) :=
      le_iSup_of_le i.val (le_iSup (fun _ : keeps false m i.val =>
        (joint i.val : Submodule ℂ (Tensor S D))) i.property)
    exact hle (Submodule.smul_mem _ _ (hu i))
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : 0 < eigenGram a i.val := lt_of_lt_of_le (by positivity) (hl i hi)
    have he' : (eigenGram a i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
    rw [map_smul, gram_joint (hm.trans hma) (hu i) (hn i hi)]
    change (((eigenGram a i.val)⁻¹:ℝ):ℂ) • (eigenGram a i.val:ℂ) • u i = _
    rw [Complex.ofReal_inv,inv_smul_smul₀ he']
  · rw [split_inner s hu (fun i => (eigenGram a i.val)⁻¹),split_norm s hu, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (hl i hi)

#print axioms inverse_form
end PriorCheck.Slot
