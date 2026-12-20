import ShapeCount
import ShapeEstimate
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {b k : ℕ} {R : ℝ}

lemma magnitude {x a : ℝ} (hn : 0 ≤ R)
    (small : a ≤ (1/8192:ℝ)^2) (pos : 0 ≤ a) (sq : x^2 ≤ R^2 * a^k) :
    x ≤ R * (1/8192:ℝ)^k := by
  have h : x^2 ≤ (R * (1/8192:ℝ)^k)^2 := by
    rw [mul_pow,←pow_mul,Nat.mul_comm k,pow_mul]
    exact sq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos small _) (sq_nonneg R))
  by_contra! bad
  have nn : 0 ≤ R * (1/8192:ℝ)^k := by positivity
  nlinarith

theorem slice {E : Type} [Fintype E] (p : E → Label b k)
    (single : Function.Injective p) (pos : 0 < k)
    (cost : E → ℝ) (hn : 0 ≤ R)
    (bd : ∀ i, cost i ≤ R*(1/8192:ℝ)^k) :
    (∑ i, cost i) ≤ R*(1/2:ℝ)^k := by
  calc
    _ ≤ ∑ _ : E, R*(1/8192:ℝ)^k := sum_le_sum fun i _ => bd i
    _ ≤ (4096:ℝ)^k*(R*(1/8192:ℝ)^k) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count p single pos) (by positivity)
    _ = _ := by rw [mul_left_comm,←mul_pow];norm_num

lemma geometric (m d : ℕ) :
    (∑ i ∈ range d, (1/2:ℝ)^(m+1+i)) + (1/2:ℝ)^(m+d) = (1/2:ℝ)^m := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,show m+1+d=m+d+1 by omega,show m+(d+1)=m+d+1 by omega,pow_succ]
    linarith

/-- Uniform estimate for every truncation of the correction. -/
theorem tail (m d : ℕ) (E : ℕ → Type) [∀ k, Fintype (E k)]
    (p : ∀ k, E k → Label b k) (single : ∀ k, Function.Injective (p k))
    (cost : ∀ k, E k → ℝ) (hn : 0 ≤ R)
    (bd : ∀ k, m < k → ∀ i, cost k i ≤ R*(1/8192:ℝ)^k) :
    (∑ i ∈ range d, ∑ z, cost (m+1+i) z) ≤ R*(1/2:ℝ)^m := by
  calc
    _ ≤ ∑ i ∈ range d, R*(1/2:ℝ)^(m+1+i) := by
      refine sum_le_sum fun i _ => ?_
      exact slice (p _) (single _) (by omega) _ hn (bd _ (by omega))
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hn
      have h := geometric m d
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (1/2:ℝ)^(m+d))).trans_eq h

#print axioms tail
end PriorCheck.Shape
