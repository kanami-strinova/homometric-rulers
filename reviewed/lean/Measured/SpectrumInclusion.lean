import SpectrumRange

namespace PriorCheck.Slot
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {a m : ℕ}

/-- Larger integral colour budgets include all retained components. -/
theorem range_mono (alt : Bool) (hm : 0 < m) (hma : m ≤ a) :
    LinearMap.range (rawOp alt m : Module.End ℂ (Tensor S D)) ≤
      LinearMap.range (rawOp alt a : Module.End ℂ (Tensor S D)) := by
  have ha := hm.trans_le hma
  rw [range_joint alt hm, range_joint alt ha]
  refine iSup_le fun χ => iSup_le fun hk => ?_
  intro f hf
  by_cases hn : f = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have keep : keeps alt a χ := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := factor_pos hm hf hn ((keeps_iff alt hm hf hn).mp hk) j
    have hma' : (m:ℝ) ≤ a := by exact_mod_cast hma
    exact (h.trans_le (by
      cases alt
      · simp only [factor, Bool.false_eq_true, if_false]; linarith
      · simp only [factor, if_true]; linarith)).ne'
  exact (le_iSup_of_le χ (le_iSup (fun _ : keeps alt a χ =>
    (joint χ : Submodule ℂ (Tensor S D))) keep) :
    (joint χ : Submodule ℂ (Tensor S D)) ≤ _) hf

#print axioms range_mono
end PriorCheck.Slot
