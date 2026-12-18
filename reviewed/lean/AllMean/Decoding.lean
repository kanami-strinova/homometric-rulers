import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AllMean
open Finset
variable {b : ℕ}

/-- Bernoulli's inequality gives the monotone step without logarithms. -/
lemma survival_step (hb : 2 ≤ b) :
    (1 - 1/(b:ℝ))^b ≤ (1 - 1/((b:ℝ)+1))^(b+1) := by
  have hp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp' : 0 < (b:ℝ) := by linarith
  have hr : 0 < ((b:ℝ)-1) := by linarith
  let a := 1 - 1/(b:ℝ)
  let d := 1 - 1/((b:ℝ)+1)
  let t := 1/(((b:ℝ)-1)*((b:ℝ)+1))
  have ha : 0 ≤ a := by unfold a; rw [sub_nonneg,div_le_iff₀ hp']; linarith
  have hd : 0 ≤ d := by unfold d; rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
  have he : d = a*(1+t) := by unfold d a t; field_simp; ring
  have h₁ : 1 ≤ (1+(b:ℝ)*t)*d := by
    unfold t d
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht : 0 < t := by unfold t; positivity
  have h₂ : 1+(b:ℝ)*t ≤ (1+t)^b :=
    one_add_mul_le_pow (by linarith) _
  change a^b ≤ d^(b+1)
  calc
    _ ≤ a^b * ((1+t)^b * d) :=
      le_mul_of_one_le_right (by positivity) (h₁.trans (mul_le_mul_of_nonneg_right h₂ hd))
    _ = d^(b+1) := by rw [← mul_assoc, ← mul_pow, ← he, pow_succ]

lemma survival (hb : 2 ≤ b) : (1:ℝ)/4 ≤ (1 - 1/(b:ℝ))^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => simpa only [Nat.cast_add,Nat.cast_one] using ih.trans (survival_step hb)

/-- Sum of squared losses if index i carries the signal h. -/
noncomputable def loss (h : ℝ) (a : Fin b → ℝ) (i : Fin b) :=
  ∑ j, (a j - (if j = i then h else 0))^2

lemma loss_eq (h : ℝ) (a : Fin b → ℝ) (i : Fin b) :
    loss h a i = (∑ j, (a j)^2) + (h^2-2*h*a i) := by
  have e (j : Fin b) :
      (a j - (if j=i then h else 0))^2 =
        (a j)^2 + if j=i then h^2-2*h*a i else 0 := by
    by_cases hj : j=i
    · rw [hj]; simp; ring
    · simp [hj]
  unfold loss
  simp_rw [e]
  simp [sum_add_distrib]

/-- With m surviving positions, the sum of their losses is at least (m-1) h². -/
theorem decode (I : Finset (Fin b)) (h : ℝ) (a : Fin b → ℝ) :
    h^2 * ((I.card:ℝ)-1 + (if I = ∅ then 1 else 0)) ≤ ∑ i ∈ I, loss h a i := by
  by_cases he : I=∅
  · simp [he]
  let m : ℝ := I.card
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  have e := sum_nonneg (s:=I) (f:=fun j => m^2*(a j)^2 - (2*h*m)*a j + h^2)
    (fun j _ => by dsimp; nlinarith [sq_nonneg (m*a j - h)])
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at e
  have h₁ := sum_le_sum_of_subset_of_nonneg 
      (subset_univ I) (f:=fun j => (a j)^2) (by intros; exact sq_nonneg _)
  simp_rw [loss_eq]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,if_neg he]
  apply le_of_mul_le_mul_left _ hm

  unfold m at *
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (I.card:ℝ))]

#print axioms survival
#print axioms decode
end AllMean

