import BiasBound
import Mathlib.Data.Nat.Choose.Basic

open Finset
noncomputable section
namespace MomentGrid

theorem weights (k j : ℕ) (w : ℕ → ℝ) :
    mass k w j = ∑ i ∈ range (k+1), (k.choose i : ℝ)*w (i+j) := by
  induction k generalizing j with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass,ih,ih]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,zero_add,
      Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
    have hj (i : ℕ) : i+1+j=i+(j+1) := by omega
    simp only [hj]
    have tailEq :
        (∑ i ∈ range (k+1), (k.choose i : ℝ)*w (i+j)) =
        (∑ i ∈ range (k+1), (k.choose (i+1) : ℝ)*w (i+(j+1))) + w j := by
      conv_lhs => rw [sum_range_succ']
      conv_rhs => arg 1; rw [sum_range_succ]
      simp [hj]
    rw [tailEq]
    ring

/-- The paper's grid calculation. The probability representation
and series approximation of the transformed means are explicit inputs. -/
theorem grid {k : ℕ} (s t d w : ℕ → ℝ) (u a b M : ℝ)
    (dp : ∀ i, 0 < d i) (up : 0 < u) (bp : 0 < b)
    (gap : a < b*k) (wp : ∀ j ≤ k, 0 < w j)
    (mix : Mixture k (fun j => w j*s j))
    (coef : Series k (fun j => w j*t j) (fun i => u^i*d i*(a-b*i)))
    (err : ∀ j ≤ k, |s j - t j| ≤ M) :
    let L := (k.factorial:ℝ)*u^k*d k*(b*k-a) /
      (∑ i ∈ range (k+1), (k.choose i:ℝ)*w i)
    0 < L ∧ L ≤ M := by
  have neg := mul_neg_of_pos_of_neg (mul_pos (pow_pos up k) (dp k)) (sub_neg.mpr gap)
  have tail (i : ℕ) (hi : i ≥ k) : u^i*d i*(a-b*i) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (mul_pos (pow_pos up _) (dp i)).le
    exact sub_nonpos.mpr (gap.le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) bp.le))
  have h := bias w s t (fun i => u^i*d i*(a-b*i)) wp neg tail mix coef err
  simp only [weights,Nat.add_zero] at h
  rwa [show -(u^k*d k*(a-b*k))*k.factorial = (k.factorial:ℝ)*u^k*d k*(b*k-a) by ring] at h

#print axioms weights
#print axioms grid
end MomentGrid
