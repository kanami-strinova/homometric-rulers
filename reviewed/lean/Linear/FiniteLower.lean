import Counting
open Finset
noncomputable section
namespace LinearCode

/-- The transcript budget follows from a single lower bound on the number
of noise matrices. There is no asymptotic information inequality. -/
theorem budget {M K j r n : ℕ} (hm : M = 2^(j*j))
    (hk : M ≤ 2^(r*r+2) * K) (hn : 1 + (r*r+2)*n ≤ j*j) :
    2 * M ^ n ≤ M * K ^ n := by
  calc
    _ ≤ 2 * (2^(r*r+2)*K)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk n)
    _ = 2^(1+(r*r+2)*n) * K^n := by rw [pow_add _ 1,pow_one,pow_mul 2 (r*r+2),mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [hm]; exact Nat.pow_le_pow_right (by decide) hn)

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
abbrev Array2 (V : Type) := V → V → ℝ
def loss (u v : Array2 V) := ∑ x ∈ (univ.erase 0), ∑ y, (u x y - v x y)^2

theorem triangle (u v z : Array2 V) :
    loss u v ≤ 2 * loss u z + 2 * loss v z := by
  simp only [loss,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  linarith only [sq_nonneg (u x y + v x y - 2 * z x y)]

variable {A B : Type} [AddCommGroup A] [Fintype A] [Fintype B] [Nonempty B]

/-- Uniform draws of noise B, shift by the true map, then an arbitrary
common observation function H (e.g., the rescaled one-hot array).
Estimator can be any function of all n observed arrays. -/
theorem finite_lower (n j r : ℕ) (b c : ℝ) (φ : A → V → V)
    (lin : ∀ a x y, φ a (x+y) = φ a x + φ a y) (faithful : Function.Injective φ)
    (N : B → A) (uniq : Function.Injective N) (H : A → Array2 V)
    (est : (Fin n → Array2 V) → Array2 V)
    (hm : Fintype.card A = 2^(j*j))
    (hk : Fintype.card A ≤ 2^(r*r+2) * Fintype.card B) (hn : 1 + (r*r+2)*n ≤ j*j) :
    ∃ a, (Fintype.card V:ℝ)*b^2 / 8 ≤
      (∑ z : Fin n → B, loss (entry b c (φ a))
        (est (fun i => H (a + N (z i))))) / (Fintype.card B:ℝ)^n := by
  let R := fun a (y : Fin n → A) => loss (entry b c (φ a)) (est (fun i => H (y i)))
  have h : ∀ a a' (y : Fin n → A), R a y < (Fintype.card V:ℝ)*b^2/4 →
      R a' y < (Fintype.card V:ℝ)*b^2/4 → a = a' := by
    intro a a' y h₁ h₂
    by_contra hne
    have gap := packed b c _ _ (lin a) (lin a') (fun e => hne (faithful e))
    have d := gap.trans (triangle _ _ (est (fun i => H (y i))))
    unfold R at h₁ h₂
    linarith only [d,h₁,h₂]
  obtain ⟨a,ha⟩ := count_risk n (fun (a : A) z => a + N z)
    (fun _ _ _ e => uniq (add_left_cancel e)) R
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ (by positivity) h (budget hm hk hn)
  rw [div_div,show (4:ℝ)*2 = 8 by norm_num] at ha
  exact ⟨a,ha⟩

#print axioms budget
#print axioms finite_lower
end LinearCode
