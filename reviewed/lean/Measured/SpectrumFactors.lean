import SpectrumProduct

namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {χ : S → ℂ} {f : Tensor S D} {m : ℕ} {alt : Bool}

theorem prefix_nonneg (alt : Bool) (hm : 0 < m) (hf : f ∈ joint χ) (hn : f ≠ 0)
    (s : Finset S) (hs : initial s) : 0 ≤ ∏ j ∈ s, factor alt m χ j := by
  have h := raw_positive alt s m f
  rw [raw_product alt hm hf hn s hs, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  change 0 ≤ ((m:ℂ)^(Fintype.card S - s.card) * ((∏ j ∈ s, factor alt m χ j : ℝ) : ℂ) * ((‖f‖:ℝ):ℂ)^2).re at h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have ha : 0 < (m:ℝ) := by exact_mod_cast hm
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left h (pow_pos (norm_pos_iff.mpr hn) _)) (pow_pos ha _)

theorem factor_pos (hm : 0 < m) (hf : f ∈ joint χ) (hn : f ≠ 0)
    (hkeep : raw alt m Finset.univ f ≠ 0) (i : S) : 0 < factor alt m χ i := by
  have hnz : ∀ j : S, factor alt m χ j ≠ 0 := by
    intro j he
    have hz := Finset.prod_eq_zero (s:=Finset.univ) (f:=factor alt m χ)
      (Finset.mem_univ j) he
    have hr := raw_full alt hm hf hn
    rw [hz,Complex.ofReal_zero, zero_smul] at hr
    exact hkeep hr
  have h1 : initial (before i) := fun _ hj _ hk => mem_before.mpr (hk.trans (mem_before.mp hj))
  have h2 : initial (insert i (before i)) := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with e|he
    · exact Finset.mem_insert_of_mem (mem_before.mpr (hy.trans_eq e))
    · exact Finset.mem_insert_of_mem (h1 x he y hy)
  have hpre := prefix_nonneg alt hm hf hn _ h1
  have hnext := prefix_nonneg alt hm hf hn _ h2
  rw [Finset.prod_insert (show i ∉ before i from fun h => lt_irrefl i (mem_before.mp h))] at hnext
  have hpos := lt_of_le_of_ne hpre (Ne.symm (Finset.prod_ne_zero_iff.mpr (fun j _ => hnz j)))
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnext hpos) (hnz i).symm

theorem gram_joint {a : ℕ} (ha : 0 < a) (hf : f ∈ joint χ) (hn : f ≠ 0) :
    applyKernel (gram a) f =
      ((((∏ j, factor false a χ j : ℝ) / (Fintype.card S).factorial : ℝ) : ℂ)) • f := by
  rw [raw_gram,raw_full false ha hf hn,smul_smul,Complex.ofReal_div,Complex.ofReal_natCast,
    div_eq_inv_mul]

#print axioms factor_pos
#print axioms gram_joint
end PriorCheck.Slot
