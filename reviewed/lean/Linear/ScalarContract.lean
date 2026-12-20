import ScalarApprox
open Finset Classical
noncomputable section
namespace LinearCode.Gauss.Approx

theorem Tends.converges {f : ℕ → ℝ} {a : ℝ} (h : Tends f a) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n - a| < ε := by
  obtain ⟨C,_,err⟩ := h
  intro ε pos
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N,fun n hn => lt_of_le_of_lt (err n) ?_⟩
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ pos).mp (lt_of_lt_of_le hN
    ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))

variable (n : ℕ) (f g : ℝ → ℝ)

lemma A_const (v : ℝ) : A n (fun _ => v) = v := by
  have h : (Fintype.card (Sample n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Sample n)).ne'
  rw [A,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ h]

lemma A_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ A n f :=
  mul_nonneg (by positivity) (sum_nonneg (fun b _ => h (value n b)))

lemma A_add : A n (fun x => f x + g x) = A n f + A n g := by
  simp only [A,sum_add_distrib,mul_add]

lemma A_scale (v : ℝ) : A n (fun x => v*f x) = v*A n f := by
  simp only [A,←mul_sum]
  ring

/-- The approximants are finite uniform averages. The test functions need
    no measurability assumptions at any finite stage. Convergence here is
    moment by moment, with no assertion of convergence for arbitrary tests. -/
theorem finite_approximation :
    ∃ B : ℕ → (ℝ → ℝ) → ℝ,
      (∀ n f, B n f = (Fintype.card (Sample n) : ℝ)⁻¹ * ∑ b, f (value n b)) ∧
      (∀ n v, B n (fun _ => v) = v) ∧
      (∀ n f, (∀ x, 0 ≤ f x) → 0 ≤ B n f) ∧
      (∀ n f g, B n (fun x => f x + g x) = B n f + B n g) ∧
      (∀ n f v, B n (fun x => v*f x) = v*B n f) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |B n (fun x => x^k) - scalar k| < ε :=
  ⟨A,fun _ _ => rfl,A_const,A_nonneg,A_add,A_scale,fun k => (moments k).converges⟩

#print axioms finite_approximation
end LinearCode.Gauss.Approx
