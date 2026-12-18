import Projection
open Finset
noncomputable section
namespace SRGAudit.Walsh
variable {E : Type} [Fintype E] [DecidableEq E]

def sign (u v : Bool) : ℤ := if u && v then -1 else 1
def char (b f : E → Bool) := ∏ e, sign (b e) (f e)
def tr (v : (E → Bool) → ℤ) (b : E → Bool) := ∑ f, v f * char b f

lemma local_ortho (x y : Bool) :
    (∑ t, sign t x * sign t y) = if x = y then 2 else 0 := by
  cases x <;> cases y <;> decide

theorem ortho (f g : E → Bool) :
    (∑ b, char b f * char b g) = if f = g then 2^Fintype.card E else 0 := by
  have hp := Fintype.prod_sum (κ := fun _ : E => Bool)
    (fun i t => sign t (f i) * sign t (g i))
  simp only [char, ← prod_mul_distrib, ← hp, local_ortho, Fintype.prod_ite_zero,
    prod_const, card_univ, funext_iff]

theorem inverse (v : (E → Bool) → ℤ) (g : E → Bool) :
    (∑ b, tr v b * char b g) = v g * 2^Fintype.card E := by
  simp only [tr, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, ortho]
  rw [sum_eq_single g]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem injective : Function.Injective (@tr E _ _) := by
  intro v w eq
  funext g
  have e := inverse v g
  rw [eq, inverse] at e
  exact mul_right_cancel₀ (by positivity : (2:ℤ)^Fintype.card E ≠ 0) e.symm

theorem scale (u v : (E → Bool) → ℤ) (c : ℤ)
    (h : ∀ b, tr u b = c * tr v b) : u = fun g => c * v g := by
  apply injective
  funext b
  rw [h]
  simp only [tr, mul_sum, mul_assoc]

end SRGAudit.Walsh
