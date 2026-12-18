import Projection
open Finset
noncomputable section
namespace SRGAudit
variable {L X : Type} [AddCommGroup L]

/-- A perfect symmetric binary pairing in its ±1 character representation. -/
structure Pairing (L : Type) [AddCommGroup L] where
  χ : L → L → ℤ
  two : ∀ z : L, z + z = 0
  symm : ∀ x y, χ x y = χ y x
  zero : ∀ x, χ x 0 = 1
  add : ∀ x y z, χ x (y+z) = χ x y * χ x z
  detects : ∀ z : L, z ≠ 0 → ∃ x, χ x z = -1

namespace Pairing
variable (w : Pairing L)

lemma sq (x y : L) : w.χ x y * w.χ x y = 1 := by
  rw [← w.add, w.two, w.zero]

lemma add_left (x y z : L) : w.χ (x+y) z = w.χ x z * w.χ y z := by
  rw [w.symm (x+y), w.add, w.symm z x, w.symm z y]

lemma ortho [Fintype L] [DecidableEq L] (z : L) :
    (∑ x, w.χ x z) = if z = 0 then (Fintype.card L : ℤ) else 0 := by
  by_cases h : z = 0
  · simp [h, w.zero]
  rw [if_neg h]
  obtain ⟨v, hv⟩ := w.detects z h
  have hs := Equiv.sum_comp (Equiv.addRight v) (fun t => w.χ t z)
  change (∑ x, w.χ (x + v) z) = ∑ x, w.χ x z at hs
  simp only [w.add_left, hv, mul_neg_one, sum_neg_distrib] at hs
  omega

lemma orthogonal [Fintype L] [DecidableEq L] (x y : L) :
    (∑ t, w.χ t x * w.χ t y) = if x = y then (Fintype.card L : ℤ) else 0 := by
  have h : x+y=0 ↔ x=y := by
    constructor
    · intro e; exact add_right_cancel (e.trans (w.two y).symm)
    · rintro rfl; exact w.two _
  simp only [← w.add, w.ortho, h]

lemma chi_nsmul (u z : L) (n : ℕ) : w.χ u (n • z) = w.χ u z ^ n := by
  induction n with
  | zero => simp [zero_nsmul, w.zero]
  | succ n ih => rw [succ_nsmul, w.add, ih, pow_succ]

lemma chi_sum {I : Type} (u : L) (s : Finset I) (g : I → L) :
    w.χ u (∑ i ∈ s, g i) = ∏ i ∈ s, w.χ u (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.zero]
  | @insert i s hi ih => rw [sum_insert hi, w.add, ih, prod_insert hi]

variable [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
def host (π : X → X ≃ L) (σ : X → X → ℤ) (x : X) (u : L) (y : X) (v : L) :=
  σ x y * w.χ u (π x y) * w.χ v (π y x)

omit [DecidableEq X] in
lemma rows (π : X → X ≃ L) (hz : ∀ x, π x x = 0) (σ : X → X → ℤ)
    (hd : ∀ x, σ x x = 1) (x : X) (u : L) :
    (∑ y, ∑ v, w.host π σ x u y v) = Fintype.card L := by
  unfold host
  simp only [← mul_sum, w.ortho]
  rw [sum_eq_single x]
  · simp [hd,hz,w.zero]
  · intro y _ h
    have hh : π y x ≠ 0 := fun e => h ((π y).injective ((hz y).trans e.symm))
    simp [hh]
  · simp

theorem gram (π : X → X ≃ L) (σ : X → X → ℤ)
    (hs : ∀ x y, σ x y * σ x y = 1) (x x' : X) (u u' : L) :
    (∑ y, ∑ v, w.host π σ x u y v * w.host π σ x' u' y v) =
    if x = x' ∧ u = u' then (Fintype.card L : ℤ)^2 else 0 := by
  by_cases eq : x = x'
  · subst x'
    have block (y : X) (v : L) :
        w.host π σ x u y v * w.host π σ x u' y v =
        w.χ u (π x y) * w.χ u' (π x y) := by
      unfold host
      calc
        _ = σ x y * σ x y * (w.χ v (π y x) * w.χ v (π y x)) *
            (w.χ u (π x y) * w.χ u' (π x y)) := by ring
        _ = _ := by rw [hs, w.sq, one_mul, one_mul]
    simp only [block, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, true_and]
    have hh := Equiv.sum_comp (π x) (fun t => w.χ t u * w.χ t u')
    simp only [w.symm u, w.symm u'] 
    rw [hh, w.orthogonal]
    split <;> ring
  · rw [if_neg (by simp [eq])]
    refine sum_eq_zero ?_
    intro y _
    have h : π y x ≠ π y x' := fun h => eq ((π y).injective h)
    unfold host
    simp only [show ∀ v, σ x y * w.χ u (π x y) * w.χ v (π y x) * (σ x' y * w.χ u' (π x' y) * w.χ v (π y x')) =
          (σ x y * w.χ u (π x y) * (σ x' y * w.χ u' (π x' y))) *
          (w.χ v (π y x) * w.χ v (π y x')) from fun v => by ring]
    rw [← mul_sum, w.orthogonal, if_neg h, mul_zero]
end Pairing
end SRGAudit
