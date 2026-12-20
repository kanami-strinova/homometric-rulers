import SpectrumFactors

namespace PriorCheck.Slot
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {χ : S → ℂ} {f : Tensor S D} {a m : ℕ}

noncomputable def eigenGram (a : ℕ) (χ : S → ℂ) : ℝ :=
  (∏ j, factor false a χ j) / (Fintype.card S).factorial

theorem lower_gram (hm : 0 < m) (hma : m ≤ a) (hf : f ∈ joint χ) (hn : f ≠ 0)
    (hkeep : raw false m Finset.univ f ≠ 0) :
    ((a:ℝ) - m)^Fintype.card S / (Fintype.card S).factorial ≤ eigenGram a χ ∧
    applyKernel (gram a) f = (eigenGram a χ : ℂ) • f := by
  refine ⟨?_, gram_joint (hm.trans_le hma) hf hn⟩
  unfold eigenGram
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hma' : (m:ℝ) ≤ (a:ℝ) := by exact_mod_cast hma
  rw [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hma')
  intro i _
  have h := factor_pos hm hf hn hkeep i
  simp only [factor,Bool.false_eq_true,if_false] at h ⊢
  linarith

theorem upper_gram (hm : 0 < m) (ha : 0 < a) (hf : f ∈ joint χ) (hn : f ≠ 0)
    (hkeep : raw true m Finset.univ f ≠ 0) :
    eigenGram a χ ≤ ((a:ℝ) + m)^Fintype.card S / (Fintype.card S).factorial ∧
    applyKernel (gram a) f = (eigenGram a χ : ℂ) • f := by
  refine ⟨?_, gram_joint ha hf hn⟩
  unfold eigenGram
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hz : raw false a Finset.univ f = 0
  · rw [raw_full false ha hf hn, smul_eq_zero] at hz
    have he := Complex.ofReal_eq_zero.mp (hz.resolve_right hn)
    rw [he]
    positivity
  rw [← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun i _ => (factor_pos ha hf hn hz i).le)
  intro i _
  have h := factor_pos hm hf hn hkeep i
  simp only [factor,Bool.false_eq_true,if_false,if_true] at h ⊢
  linarith

#print axioms lower_gram
#print axioms upper_gram
end PriorCheck.Slot
