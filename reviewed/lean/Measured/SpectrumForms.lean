import SpectrumResolve

namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {a m : ℕ} {alt : Bool}

theorem gram_pos (a : ℕ) (f : Tensor S D) :
    0 ≤ (⟪f, applyKernel (gram a) f⟫_ℂ).re := by
  rw [raw_gram, inner_smul_right, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (raw_positive _ _ _ _)

theorem split_gram (ha : 0 < a) (s : Finset (Kept S alt m)) {u : Kept S alt m → Tensor S D}
    (hu : ∀ i, u i ∈ joint i.val) (hn : ∀ i ∈ s, u i ≠ 0) :
    (⟪∑ i ∈ s, u i, applyKernel (gram a) (∑ i ∈ s, u i)⟫_ℂ).re =
      ∑ i ∈ s, eigenGram a i.val * ‖u i‖^2 := by
  rw [map_sum, ← split_inner s hu (fun i => eigenGram a i.val)]
  have h : ∀ i ∈ s, applyKernel (gram a) (u i) = (eigenGram a i.val : ℂ) • u i :=
    fun i hi => gram_joint ha (hu i) (hn i hi)
  rw [Finset.sum_congr rfl h]

theorem lower_form (hm : 0 < m) (hma : m ≤ a) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (rawOp false m)) :
    ((a:ℝ) - m)^Fintype.card S / (Fintype.card S).factorial * ‖f‖^2 ≤
      (⟪f,applyKernel (gram a) f⟫_ℂ).re := by
  obtain ⟨s,u,hu,hn,rfl⟩ := resolve_range hm hf
  rw [split_gram (hm.trans_le hma) s hu hn, split_norm s hu, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (lower_gram hm hma (hu i) (hn i hi)
    ((keeps_iff false hm (hu i) (hn i hi)).mp i.property)).1

theorem upper_form (hm : 0 < m) (ha : 0 < a) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (rawOp true m)) :
    (⟪f,applyKernel (gram a) f⟫_ℂ).re ≤
      ((a:ℝ) + m)^Fintype.card S / (Fintype.card S).factorial * ‖f‖^2 := by
  obtain ⟨s,u,hu,hn,rfl⟩ := resolve_range hm hf
  rw [split_gram ha s hu hn, split_norm s hu, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (upper_gram hm ha (hu i) (hn i hi)
    ((keeps_iff true hm (hu i) (hn i hi)).mp i.property)).1

#print axioms gram_pos
#print axioms lower_form
#print axioms upper_form
end PriorCheck.Slot
