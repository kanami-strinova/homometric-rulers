import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace PriorCheck

lemma alt_choose (d : ℕ) :
    (∑ i ∈ range (d+1), (-1:ℝ)^i * d.choose i) = if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero _), sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, pow_succ, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    have u : (∑ i ∈ range (d + 1), (-1 : ℝ)^i * -1 * d.choose i) =
        -∑ i ∈ range (d+1), (-1 : ℝ)^i * d.choose i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have v : (∑ i ∈ range (d+1), (-1:ℝ)^i * -1 * d.choose (i+1)) + 1 =
        ∑ i ∈ range (d+1), (-1 : ℝ)^i * d.choose i := by
      have eq := sum_range_succ' (fun i => (-1:ℝ)^i * d.choose i) (d+1)
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : d < d+1)] at eq
      simpa [pow_succ] using eq.symm
    linarith

def U (t : ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then t^(i-j) / (i-j).factorial else 0

/-- Diagonal and off-diagonal entries of U(-1)U(1). -/
theorem triangle_inverse (i j : ℕ) :
    (∑ a ∈ range (i+1), U (-1) i a * U 1 a j) = if i = j then 1 else 0 := by
  by_cases hj : j ≤ i
  · let d := i-j
    have hd : d + j = i := by omega
    have split : (∑ a ∈ range (i+1), U (-1) i a * U 1 a j) =
        ∑ a ∈ range (d+1), U (-1) i (j+a) * U 1 (j+a) j := by
      conv_lhs => arg 1; rw [show i + 1 = j + (d+1) by omega]
      rw [sum_range_add]
      have zero : (∑ a ∈ range j, U (-1) i a * U 1 a j) = 0 := by
        exact sum_eq_zero fun a ha => by
          have h := mem_range.mp ha
          simp [U,not_le.mpr h]
      rw [zero, zero_add]
    rw [split]
    by_cases eq : i = j
    · simp [d,eq,U]
    · rw [if_neg eq]
      have pos : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
      apply mul_left_cancel₀ pos
      rw [mul_zero, mul_sum]
      have hd' : d ≠ 0 := by omega
      have alt := alt_choose d
      rw [if_neg hd'] at alt
      conv_rhs => rw [← alt]
      refine sum_bij' (fun a _ => d-a) (fun a _ => d-a) ?_ ?_ ?_ ?_ ?_
      · intro a _; simp only [mem_range]; omega
      · intro a _; simp only [mem_range]; omega
      · intro a ha; have h := mem_range.mp ha; change d-(d-a)=a; omega
      · intro a ha; have h := mem_range.mp ha; change d-(d-a)=a; omega
      · intro a ha
        change _ = (-1:ℝ)^(d-a) * d.choose (d-a)
        have h := mem_range.mp ha
        have hf : (d.factorial:ℝ) =
            d.choose (d-a) * ((d-a).factorial : ℝ) * a.factorial := by
          have fact := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le d a)
          rw [show d-(d-a)=a by omega] at fact
          exact_mod_cast fact.symm
        rw [U,U,if_pos (by omega : j+a ≤ i),if_pos (by omega : j ≤ j+a),
          show i-(j+a)=d-a by omega, show j+a-j=a by omega, one_pow,hf]
        have h1 : ((d-a).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (d-a)).ne'
        have h2 : (a.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc
          _ = (-1:ℝ)^(d-a) * d.choose (d-a) *
             (((d-a).factorial:ℝ) * ((d-a).factorial:ℝ)⁻¹) *
             ((a.factorial:ℝ) * (a.factorial:ℝ)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_one,mul_one]
  · rw [if_neg (by omega : i ≠ j)]
    refine sum_eq_zero ?_
    intro a ha
    have h := mem_range.mp ha
    simp [U, show ¬ j ≤ a by omega]

/-- Direct sum of the identity on indices below c and U(1) on the remaining block. -/
def trunc (c a j : ℕ) : ℝ := if c ≤ j then U 1 a j else if a = j then 1 else 0

def K (c i j : ℕ) : ℝ := ∑ a ∈ range (i+1), U (-1) i a * trunc c a j

lemma high_column {c j : ℕ} (h : c ≤ j) (i : ℕ) :
    K c i j = if i = j then 1 else 0 := by
  simpa only [K,trunc,if_pos h] using triangle_inverse i j

end PriorCheck



