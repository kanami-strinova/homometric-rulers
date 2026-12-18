import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Sumsets
open Finset
/-- The terms x are the projected coordinates of a rotated first harmonic.
The hypotheses below bound the sums of the second and fourth Chebyshev polynomials. -/
structure Band (k : ℕ) where
  x : Fin k → ℝ
  q : ℝ
  r : ℝ
  m : ℝ
  positive : 0 < k
  inRange : ∀ i, -1 ≤ x i ∧ x i ≤ 1
  mean : ∑ i, x i = k * m
  second : ∑ i, (2 * (x i)^2 - 1) ≤ k*q
  fourth : -(k:ℝ)*r ≤ ∑ i, (1 - 8 * ((x i)^2 * (1 - (x i)^2)))
  nonneg : 0 ≤ m

variable {k : ℕ} {A B C : Band k} {c : ℝ}

lemma weak (A : Band k) (h : A.q ≤ 19/100) : A.m ≤ 7714/10000 := by
  have hp : (0:ℝ) < k := by exact_mod_cast A.positive
  have hs := A.second
  rw [sum_sub_distrib, ← mul_sum] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have e := sum_nonneg (s:=univ) (f:=fun i => (A.x i)^2 - (2*A.m)*A.x i + A.m^2)
    (fun i _ => by dsimp; nlinarith [sq_nonneg (A.x i - A.m)])
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, A.mean] at e
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have hw : A.m^2 ≤ 119/200 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  apply le_of_not_gt; intro hw'
  nlinarith

lemma cert (x : ℝ) (lo : -1 ≤ x) (hi : x ≤ 1) :
    95/128 * (1-x^2) - 125/384 * (x^2*(1-x^2)) ≤ 1-x := by
  have e : 1-x-(95/128 * (1-x^2) - 125/384 * (x^2*(1-x^2))) =
      (1-x)*(125/384)*(x-3/5)^2*(x+11/5) := by ring
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by norm_num))
    (sq_nonneg _)) (by linarith)

lemma strong (A : Band k) (h : A.q ≤ 19/100) (g : A.r ≤ 19/100) : A.m ≤ 748/1000 := by
  have hp : (0:ℝ) < k := by exact_mod_cast A.positive
  have hs := A.second
  have hf := A.fourth
  have H := sum_le_sum (s:=univ) (fun i _ => cert (A.x i) (A.inRange i).1 (A.inRange i).2)
  simp only [sum_sub_distrib, ← mul_sum, A.mean, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at H hs hf
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_left g hp.le]

structure HarmonicPair (A B : Band k) (c : ℝ) : Prop where
  first : 7/11 * c - (1-c) ≤ A.m * B.m
  second : A.q*B.q ≤ 1-c
  fourth : A.r*B.r ≤ 1-c

lemma HarmonicPair.symm (h : HarmonicPair A B c) : HarmonicPair B A c :=
  ⟨by rw [mul_comm B.m]; exact h.first,by rw [mul_comm]; exact h.second,
    by rw [mul_comm]; exact h.fourth⟩

lemma twoBand (h : HarmonicPair A B c) (ha : A.q ≤ 19/100) (hb : B.q ≤ 19/100) :
    c < 9639/10000 := by
  by_contra! hc
  have e : A.r ≤ 19/100 ∨ B.r ≤ 19/100 := by
    by_contra! hr
    nlinarith [h.fourth, hr.1, hr.2]
  rcases e with h₁|h₁
  · have := mul_le_mul (strong A ha h₁) (weak B hb) B.nonneg (by norm_num)
    linarith [h.first]
  · have := mul_le_mul (weak A ha) (strong B hb h₁) B.nonneg (by norm_num)
    linarith [h.first]

theorem conditional_fourier_cap (ab : HarmonicPair A B c) (ac : HarmonicPair A C c)
    (bc : HarmonicPair B C c) : c < 9639/10000 := by
  by_contra! hc
  by_cases ha : A.q ≤ 19/100
  · by_cases hb : B.q ≤ 19/100
    · exact not_lt_of_ge hc (twoBand ab ha hb)
    · have hh : C.q ≤ 19/100 := by
        apply le_of_not_gt; intro g
        nlinarith [bc.second, not_le.mp hb]
      exact not_lt_of_ge hc (twoBand ac ha hh)
  · have hb : B.q ≤ 19/100 := by
      apply le_of_not_gt; intro g
      nlinarith [ab.second, not_le.mp ha]
    have hh : C.q ≤ 19/100 := by
      apply le_of_not_gt; intro g
      nlinarith [ac.second, not_le.mp ha]
    exact not_lt_of_ge hc (twoBand bc hb hh)

#print axioms conditional_fourier_cap
end Sumsets

