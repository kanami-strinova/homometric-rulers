import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace Ranking

/-- The previous components can have arbitrary finite constants, depending on
the sample count at which each was designed. No future cost is passed in. -/
theorem schedule (C : ℕ → ℕ → ℝ) (J : ℝ) (N m : ℕ) :
    ∃ n : ℕ → ℕ, n 0 = N ∧ ∀ i < m, n i < n (i+1) ∧
      J^(i+1)*(∑ j ∈ range (i+1), C j (n j)) ≤ (n (i+1):ℝ) := by
  induction m with
  | zero => exact ⟨fun _ => N,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨n,n0,h⟩ := ih
    let L := J^(m+1)*(∑ j ∈ range (m+1), C j (n j))
    obtain ⟨k,hk⟩ := exists_nat_gt (max L (n m:ℝ))
    let r := fun j => if j ≤ m then n j else k
    have keep (j : ℕ) (hj : j ≤ m) : r j = n j := if_pos hj
    refine ⟨r,(keep 0 (by omega)).trans n0,?_⟩
    intro i hi
    have e : (∑ j ∈ range (i+1), C j (r j)) = ∑ j ∈ range (i+1), C j (n j) :=
      sum_congr rfl (fun j hj => by rw [keep j (by have := mem_range.mp hj; omega)])
    rw [e, keep i (by omega)]
    by_cases eq : i=m
    · subst i
      rw [show r (m+1) = k from if_neg (by omega)]
      exact ⟨by exact_mod_cast lt_of_le_of_lt (le_max_right ..) hk,
        (le_max_left ..).trans hk.le⟩
    rw [keep (i+1) (by omega)]
    exact h i (by omega)

def w (c J : ℝ) (i : ℕ) := c/J^i

theorem prior_cost {J c : ℝ} (hj : 0 < J) (hc : 0 ≤ c) (C : ℕ → ℝ)
    (i n : ℕ) (hn : 0 < n) (cost : J^i*(∑ j ∈ range i, C j) ≤ (n:ℝ)) :
    (c/n) * (∑ j ∈ range i, C j) ≤ w c J i := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  unfold w
  rw [div_mul_eq_mul_div,div_le_div_iff₀ np (pow_pos hj i)]
  linarith only [mul_le_mul_of_nonneg_left cost hc]

lemma w_step {J : ℝ} (hj : 0 < J) (c : ℝ) (i : ℕ) : J*w c J (i+1) = w c J i := by
  unfold w; rw [pow_succ]; field_simp; ring

def tail (c J : ℝ) (i m : ℕ) := ∑ j ∈ range m, if i < j then w c J j else 0

lemma telescoping {J : ℝ} (hj : 0 < J) (c : ℝ) (i m : ℕ) :
    (J-1)*tail c J i (m+1) = if i ≤ m then w c J i - w c J m else 0 := by
  induction m with
  | zero => simp [tail]; split <;> simp_all
  | succ m ih =>
    rw [tail,sum_range_succ,mul_add]
    rw [←tail,ih]
    split_ifs <;> first | omega | ring1 | (rw [show i=m+1 by omega]; ring1) | linarith only [w_step hj c m]


theorem future_cost {J c T : ℝ} (hc : 0 ≤ c) (ht : 2 ≤ T) (hj : J = 100*T^2)
    {i m : ℕ} (hi : i < m) :
    T^2 * (1+1/T) * tail c J i m ≤ w c J i := by
  have tp : 0 < T := by linarith
  have jp : 0 < J := by rw [hj]; positivity
  have small : T^2*(1+1/T) ≤ J-1 := by
    rw [show T^2*(1+1/T) = T^2 + T from by field_simp; ring]
    nlinarith
  have nn : 0 ≤ tail c J i m := by
    apply sum_nonneg; intro j _
    unfold w; split <;> positivity
  refine (mul_le_mul_of_nonneg_right small nn).trans ?_
  cases m with
  | zero => omega
  | succ m =>
    rw [telescoping jp,if_pos (by omega)]
    exact sub_le_self _ (by unfold w; positivity)

#print axioms schedule
#print axioms prior_cost
#print axioms telescoping
#print axioms future_cost
end Ranking


