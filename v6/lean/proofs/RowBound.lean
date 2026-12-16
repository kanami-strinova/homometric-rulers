import Isolated
open Finset Joint.Runs
noncomputable section
namespace Lower

lemma ma_row (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (i : ℤ) :
    ∑ j ∈ S, |maCov δ i j| ≤ 2 := by
  have major (j : ℤ) : |maCov δ i j| ≤ (if j=i then 1 else 0)
      + (if j=i+1 then 1/2 else 0) + (if j=i-1 then 1/2 else 0) := by
    have e : |i-j|=1 ↔ j=i+1 ∨ j=i-1 := by
      rw [abs_eq (by decide : (0:ℤ) ≤ 1)];omega
    simp only [maCov,e,abs_le]
    split_ifs <;> first | omega | constructor <;> linarith
  apply (sum_le_sum (s:=S) (fun j _ => major j)).trans
  rw [sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_eq']
  split_ifs <;> norm_num

lemma double_row (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (i j : ℤ) :
    ∑ q ∈ pairs S, |maCov δ i q.1 * maCov δ j q.2| ≤ 4 := by
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p : Site => p.1 ≤ p.2) (S ×ˢ S))
    (fun q _ _ => abs_nonneg (maCov δ i q.1 * maCov δ j q.2))).trans
  rw [sum_product]
  simp only [abs_mul,← mul_sum,← sum_mul]
  exact (mul_le_mul (ma_row S hn hu i) (ma_row S hn hu j)
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)).trans (by norm_num)

lemma row (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (p : Site) :
    ∑ q ∈ pairs S, |cov δ p q| ≤ 8 := by
  have a (q : Site) : |cov δ p q| ≤
      |maCov δ p.1 q.1 * maCov δ p.2 q.2| + |maCov δ p.2 q.1 * maCov δ p.1 q.2| := by
    unfold cov
    rw [mul_comm (maCov δ p.1 q.2)]
    exact abs_add_le .. 
  apply (sum_le_sum (s:=pairs S) (fun q _ => a q)).trans
  rw [sum_add_distrib]
  linarith [double_row S hn hu p.1 p.2,double_row S hn hu p.2 p.1]

theorem risk_upper (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (W : Coeff) :
    risk S δ W ≤ 8*(∑ p ∈ pairs S, (W p)^2) := by
  let R := fun p q => (W p)^2 * |cov δ p q|
  have a : ∑ p ∈ pairs S, ∑ q ∈ pairs S, R p q ≤ 8*(∑ p ∈ pairs S, (W p)^2) := by
    unfold R
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [← mul_sum,mul_comm 8]
    exact mul_le_mul_of_nonneg_left (row S hn hu p) (sq_nonneg _)
  have b : ∑ p ∈ pairs S, ∑ q ∈ pairs S, R q p ≤ 8*(∑ p ∈ pairs S, (W p)^2) := by
    rw [sum_comm]
    exact a
  have e : 2*risk S δ W ≤ (∑ p ∈ pairs S, ∑ q ∈ pairs S, R p q) +
      (∑ p ∈ pairs S, ∑ q ∈ pairs S, R q p) := by
    unfold risk cross
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    dsimp only [R]
    rw [cov_sym δ q p]
    rcases le_total 0 (cov δ p q) with h|h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (sq_nonneg (W p - W q)) h]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (W p + W q)) h]
  linarith

theorem trivial_bound (S : Finset ℤ) {δ v : ℝ} {h : ℕ}
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (opt : Optimal S δ h v) (m : 0 < (bin S h).card) :
    v * (bin S h).card ≤ 8 := by
  have n : (0:ℝ) < (bin S h).card := by exact_mod_cast m
  have a := (opt.2 (avg S h) (avg_mean m)).trans (risk_upper S hn hu _)
  have e : (∑ p ∈ pairs S, (avg S h p)^2) = 1 / (bin S h).card := by
    have i (p : Site) : (avg S h p)^2 = if lag p = h then 1/((bin S h).card:ℝ)^2 else 0 := by
      unfold avg indicator
      split <;> simp [div_pow]
    simp only [i,← sum_filter,sum_const,nsmul_eq_mul]
    change ((bin S h).card:ℝ) * (1 / ((bin S h).card:ℝ)^2) = 1 / (bin S h).card
    field_simp; ring
  rw [e,← mul_div_assoc,mul_one,le_div_iff₀ n] at a
  exact a

#print axioms ma_row
#print axioms risk_upper
#print axioms trivial_bound
end Lower

