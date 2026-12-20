import YoungBounds
import Tableaux
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

/-- Finite generating functions suffice. No infinite products are needed. -/
lemma geom_range (x : ℝ) (nn : 0 ≤ x) (small : x ≤ 1/2) (l : ℕ) :
    (∑ a ∈ range (l+1), x^a) ≤ 1 + 2*x := by
  induction l with
  | zero => simp; linarith
  | succ l ih =>
    have shift : (∑ a ∈ range (l+2), x^a) = 1+x*(∑ a ∈ range (l+1), x^a) := by
      rw [sum_range_succ',mul_sum]
      simp only [pow_succ',pow_zero,add_comm]
    rw [shift]
    have b : (∑ a ∈ range (l+1), x^a) ≤ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left b nn]

lemma round (t : ℝ) (low : 0 ≤ t) (high : t ≤ 3) :
    ∃ d : ℕ, ∃ w : ℝ, t = d+w ∧ 0 ≤ w ∧ w ≤ 1 ∧ 1+t ≤ 2^d*(1+w) := by
  by_cases a : t ≤ 1
  · exact ⟨0,t,by simp,low,a,by simp⟩
  by_cases b : t ≤ 2
  · refine ⟨1,t-1,?_,?_,?_,?_⟩ <;> norm_num <;> linarith
  refine ⟨2,t-2,?_,?_,?_,?_⟩ <;> norm_num <;> linarith

variable {D : Type}

lemma mass (x : D → ℝ) (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ 1/2)
    (S : Finset D) :
    ∃ m : ℕ, ∃ v : ℝ, 4 * (∑ i ∈ S, x i) = m+v ∧ 0 ≤ v ∧ v ≤ 1 ∧
      (∏ i ∈ S, (1 + 2*x i)) ≤ 2^m*(1+v) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i S out ih =>
    obtain ⟨m,v,e,v0,v1,bd⟩ := ih
    obtain ⟨d,w,eq,w0,w1,b⟩ := round (v+4*x i) (by linarith [nn i]) (by linarith [small i])
    refine ⟨m+d,w,?_,w0,w1,?_⟩
    · rw [sum_insert out,Nat.cast_add];linarith
    rw [prod_insert out,mul_comm,pow_add,mul_assoc]
    calc
      _ ≤ 2^m*(1+v)*(1+2*x i) := mul_le_mul_of_nonneg_right bd (by linarith [nn i])
      _ = 2^m*((1+v)*(1+2*x i)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by nlinarith [nn i]) b) (by positivity)

variable [Fintype D]

theorem geometric_product (x : D → ℝ) (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ 1/2)
    (M : ℕ) (trace : (∑ i, x i) ≤ M) (l : ℕ) :
    (∏ i, ∑ a : Fin (l+1), x i ^ a.val) ≤ 2^(4*M) := by
  obtain ⟨m,v,e,v0,v1,bd⟩ := mass x nn small univ
  calc
    _ ≤ ∏ i, (1+2*x i) := by
      apply prod_le_prod
      · exact fun i _ => sum_nonneg fun _ _ => pow_nonneg (nn i) _
      · exact fun i _ => by
          rw [Fin.sum_univ_eq_sum_range (fun a => x i^a)]
          exact geom_range _ (nn i) (small i) _
    _ ≤ _ := by
      rcases lt_or_ge m (4*M) with h|h
      · apply le_trans bd
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hi : (4:ℝ)*M ≤ m := by exact_mod_cast h
      have em : m = 4*M := Nat.le_antisymm (by
        have u : (m:ℝ) ≤ 4*M := by linarith
        exact_mod_cast u) h
      simpa only [em,show v=0 by linarith,add_zero,mul_one] using bd

#print axioms geometric_product
end PriorCheck.Shape
