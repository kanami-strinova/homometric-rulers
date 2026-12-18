import Decoding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace AllMean
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {b : ℕ}

/-- A letter represents the entire history of one coordinate.
A signal always has history e. Other coordinates have independent law w. -/
noncomputable def pmf (w : α → ℝ) (e : α) (i : Fin b) (y : Fin b → α) :=
  ∏ j, if j = i then (if y j = e then (1:ℝ) else 0) else w (y j)

noncomputable def base (w : α → ℝ) (y : Fin b → α) := ∏ j, w (y j)

def alive (e : α) (y : Fin b → α) := univ.filter fun i => y i = e

lemma total {w : α → ℝ} (hw : ∑ a, w a = 1) (e : α) (i : Fin b) :
    ∑ y, pmf w e i y = 1 := by
  unfold pmf
  rw [← Fintype.prod_sum (fun j : Fin b => fun u : α =>
      if j=i then (if u=e then (1:ℝ) else 0) else w u)]
  apply prod_eq_one
  intro j _
  by_cases hj : j=i <;> simp [hj,hw]

omit [DecidableEq α] in
lemma total_base {w : α → ℝ} (hw : ∑ a, w a = 1) :
    ∑ y : Fin b → α, base w y = 1 := by
  unfold base
  rw [← Fintype.prod_sum (fun _ : Fin b => w)]
  simp [hw]

omit [Fintype α] in
lemma likelihood {w : α → ℝ} (e : α) (he : (b:ℝ)*w e = 1) (i : Fin b) (y : Fin b → α) :
    pmf w e i y = if y i=e then (b:ℝ)*base w y else 0 := by
  unfold pmf base
  by_cases h : y i=e
  · rw [if_pos h,← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ (fun j => w (y j)) (mem_univ i)]
    simp only [if_true,h]
    rw [← mul_assoc,he,one_mul,one_mul]
    apply prod_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1]
  · rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (by simp [h])

lemma none_alive {w : α → ℝ} (hw : ∑ a, w a = 1) (e : α) :
    ∑ y : Fin b → α, base w y * (if alive e y = ∅ then 1 else 0) = (1-w e)^b := by
  let v : α → ℝ := fun u => if u=e then 0 else w u
  have hv : ∑ a, v a = 1-w e := by
    have he : ∀ a, v a = w a - if a=e then w e else 0 := by
      intro a
      by_cases h : a=e <;> simp [v,h]
    simp_rw [he]
    rw [sum_sub_distrib,hw]
    simp
  calc
    _ = ∑ y : Fin b → α, ∏ i, v (y i) := by
      apply sum_congr rfl
      intro y _
      by_cases h : alive e y = ∅
      · rw [if_pos h,mul_one]
        apply prod_congr rfl
        intro i hi
        have hn : y i ≠ e := fun h' => by
          have hm : i ∈ alive e y := mem_filter.mpr ⟨hi,h'⟩
          rw [h] at hm
          simp at hm
        simp [v,hn]
      · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
        rw [if_neg h,mul_zero]
        exact (prod_eq_zero (mem_univ i) (by simp [v,(mem_filter.mp hi).2])).symm
    _ = _ := by rw [← Fintype.prod_sum (fun _ : Fin b => v)]; simp [hv]

lemma sum_alive {w : α → ℝ} (hw : ∑ a, w a = 1) (e : α)
    (he : (b:ℝ)*w e = 1) (hb : 2 ≤ b) :
    ∑ y : Fin b → α, base w y * ↑(alive e y).card = 1 := by
  have h : (b:ℝ) * (∑ y : Fin b → α, base w y * ↑(alive e y).card) = b := by
    calc
      _ = ∑ y : Fin b → α, ∑ i, pmf w e i y := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        simp_rw [likelihood e he]
        rw [← sum_filter]
        simp [alive]
        ring
      _ = _ := by rw [sum_comm]; simp [total hw]
  exact mul_left_cancel₀ (show (b:ℝ) ≠ 0 by positivity) (h.trans (mul_one _).symm)

theorem block_lower {w : α → ℝ} (hn : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (e : α)
    (he : (b:ℝ)*w e = 1) (hb : 2 ≤ b) (h : ℝ) (g : (Fin b → α) → Fin b → ℝ) :
    (b:ℝ) * (h^2/4) ≤ ∑ i, ∑ y, pmf w e i y * loss h (g y) i := by
  have hp : (0:ℝ) < b := by positivity
  have he' : w e = 1/(b:ℝ) := (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans he)
  rw [sum_comm]
  calc
    _ ≤ (b:ℝ)*h^2*(1-1+(1-w e)^b) := by
      rw [he',sub_self,zero_add]
      nlinarith [mul_le_mul_of_nonneg_left (survival hb) (show 0 ≤ (b:ℝ)*h^2 by positivity)]
    _ = ∑ y : Fin b → α, ((b:ℝ) * base w y) *
        (h^2 * ((↑(alive e y).card : ℝ)-1+(if alive e y = ∅ then 1 else 0))) := by
      rw [show (1:ℝ)-1+(1-w e)^b =
          (∑ y : Fin b → α, base w y * ↑(alive e y).card) -
          (∑ y : Fin b → α, base w y) +
          (∑ y : Fin b → α, base w y * (if alive e y=∅ then 1 else 0)) by
          rw [sum_alive hw e he hb, total_base hw,none_alive hw]]
      rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      have h' := mul_le_mul_of_nonneg_left (decode (alive e y) h (g y))
        (mul_nonneg hp.le (show 0 ≤ base w y from prod_nonneg fun i _ => hn _))
      refine h'.trans_eq ?_
      rw [mul_sum]
      unfold alive
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      rw [likelihood e he]
      split <;> simp

#print axioms block_lower
end AllMean

