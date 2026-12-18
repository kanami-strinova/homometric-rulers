import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace MomentGrid
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, j => f j
  | k+1, f, j => diff k f (j+1) - diff k f j

def mass : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, j => f j
  | k+1, f, j => mass k f (j+1) + mass k f j

lemma times_x (k : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    diff (k+1) (fun i => i*f i) j =
    ((j:ℝ)+k+1)*diff (k+1) f j + ((k:ℝ)+1)*diff k f j := by
  induction k generalizing j with
  | zero => simp [diff]; ring
  | succ k ih =>
    rw [diff,ih,ih]
    simp only [diff,Nat.cast_add,Nat.cast_one]
    ring

def mon (n : ℕ) (j : ℕ) := (j:ℝ)^n

lemma mon_rec (k n : ℕ) :
    diff (k+1) (mon (n+1)) 0 =
    ((k:ℝ)+1)*(diff (k+1) (mon n) 0 + diff k (mon n) 0) := by
  rw [show mon (n+1) = fun i : ℕ => (i:ℝ)*mon n i from by funext; simp [mon,pow_succ']]
  rw [times_x]; simp only [Nat.cast_zero]; ring

lemma mon_zero (k : ℕ) (j : ℕ) : diff (k+1) (mon 0) j = 0 := by
  induction k generalizing j with
  | zero => simp [diff,mon]
  | succ k ih => rw [diff,ih,ih,sub_self]

lemma annihilate {n k : ℕ} (lt : n < k) : diff k (mon n) 0 = 0 := by
  induction n generalizing k with
  | zero => cases k with
            | zero => omega
            | succ k => exact mon_zero _ _
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [mon_rec,ih (by omega),ih (by omega),add_zero,mul_zero]

lemma factorial (k : ℕ) : diff k (mon k) 0 = k.factorial := by
  induction k with
  | zero => simp [diff,mon]
  | succ k ih =>
    rw [mon_rec,annihilate (by omega),ih,Nat.factorial_succ]
    simp

lemma nonneg (n k : ℕ) : 0 ≤ diff k (mon n) 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [diff,mon]
    | succ k => rw [mon_zero]
  | succ n ih =>
    cases k with
    | zero => simp [diff,mon]
    | succ k => rw [mon_rec]; exact mul_nonneg (by positivity) (add_nonneg (ih _) (ih _))



lemma geometric (k j : ℕ) (b : ℝ) :
    diff k (fun i => b^i) j = b^j * (b-1)^k := by
  induction k generalizing j with
  | zero => simp [diff]
  | succ k ih => rw [diff,ih,ih,pow_succ,pow_succ];ring

lemma commute (k j : ℕ) (N : ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    diff k (fun i => ∑ t ∈ range N, a t * f t i) j =
    ∑ t ∈ range N, a t * diff k (f t) j := by
  induction k generalizing j with
  | zero => simp only [diff]
  | succ k ih =>
    rw [diff,ih,ih,←sum_sub_distrib]
    simp only [diff,mul_sub]

theorem source (a b : ℕ → ℝ) (N k : ℕ)
    (ha : ∀ i < N, 0 ≤ a i) (hb : ∀ i < N, 1 ≤ b i) :
    0 ≤ diff k (fun j => ∑ i ∈ range N, a i*(b i)^j) 0 := by
  rw [commute k 0 N a (fun i j => (b i)^j)]
  refine sum_nonneg fun i hi => ?_
  simp only [geometric,pow_zero,one_mul]
  exact mul_nonneg (ha i (mem_range.mp hi)) (pow_nonneg (sub_nonneg.mpr (hb i (mem_range.mp hi))) _)

theorem target (a : ℕ → ℝ) {N k : ℕ} (h : k < N) (ha : ∀ i ≥ k, a i ≤ 0) :
    diff k (fun j => ∑ i ∈ range N, a i*mon i j) 0 ≤ a k*k.factorial := by
  rw [commute k 0 N a mon,←add_sum_erase _ _ (mem_range.mpr h),factorial]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro i _
  by_cases lt : i < k
  · rw [annihilate lt,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (ha i (by omega)) (nonneg i k)

#print axioms geometric
#print axioms factorial
#print axioms annihilate
#print axioms nonneg
#print axioms source
#print axioms target
end MomentGrid
