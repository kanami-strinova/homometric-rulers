import Character
import Rigidity
open Finset
noncomputable section
namespace SRGAudit
variable {I X L : Type} [Fintype I] [DecidableEq I]
variable [Fintype X] [DecidableEq X] [AddCommGroup L] [Fintype L] [DecidableEq L]

/-- For symmetric A, multiply the two oriented factors per unordered edge.
    The undirected host sign is s x y * s y x; no square roots required. -/
def phase (A : I → I → ℕ) (s : X → X → ℤ) (f : I → X) :=
  ∏ i, ∏ j, s (f i) (f j) ^ A i j

def moment (w : Pairing L) (π : X → X → L) (s : X → X → ℤ) (A : I → I → ℕ) :=
  ∑ f : I → X, ∑ u : I → L, ∏ i, ∏ j,
     (s (f i) (f j) * w.χ (u i) (π (f i) (f j))) ^ A i j

omit [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L] in
theorem fibre_sum (w : Pairing L) (π : X → X → L) (s : X → X → ℤ)
    (A : I → I → ℕ) (f : I → X) (u : I → L) :
    (∏ i, ∏ j, (s (f i) (f j) * w.χ (u i) (π (f i) (f j))) ^ A i j) =
    phase A s f * ∏ i, w.χ (u i) (localRow A π f i) := by
  simp only [phase, localRow, w.chi_sum, w.chi_nsmul, mul_pow, prod_mul_distrib]

open Classical in
omit [DecidableEq X] in
theorem evaluate (w : Pairing L) (π : X → X → L) (s : X → X → ℤ) (A : I → I → ℕ) :
    moment w π s A =
      (Fintype.card L : ℤ)^Fintype.card I *
        ∑ f : I → X, if Valid A π f then phase A s f else 0 := by
  unfold moment
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro f _
  simp only [fibre_sum, ← mul_sum]
  have p := Fintype.prod_sum (κ := fun _ : I => L)
    (fun i x => w.χ x (localRow A π f i))
  rw [← p]
  simp only [w.ortho, Fintype.prod_ite_zero, prod_const, card_univ]
  by_cases hv : Valid A π f
  · rw [if_pos hv]; unfold Valid at hv; rw [if_pos hv, mul_comm]
  · rw [if_neg hv]; unfold Valid at hv; rw [if_neg hv, mul_zero, mul_zero]

def flip (s : X → X → ℤ) (a b x y : X) :=
  s x y * (if x = a ∧ y = b then -1 else 1)

omit [DecidableEq I] [Fintype X] in
theorem flip_phase (A : I → I → ℕ) (s : X → X → ℤ) (f : I → X) (a b : X) :
    phase A (flip s a b) f = phase A s f * (-1 : ℤ) ^ push A f a b := by
  have factor (i j : I) :
      flip s a b (f i) (f j) ^ A i j =
        s (f i) (f j) ^ A i j *
        (-1 : ℤ) ^ (if f i = a ∧ f j = b then A i j else 0) := by
    by_cases h : f i = a ∧ f j = b
    · simp only [flip, if_pos h, mul_pow]
    · simp [flip, h]
  simp only [phase, push, factor, prod_mul_distrib, prod_pow_eq_pow_sum]

lemma sign_of_parity (n : ℕ) :
    (-1 : ℤ)^n = if n%2=1 then -1 else 1 := by
  conv => lhs; rhs; rw [← Nat.mod_add_div n 2]
  rw [pow_add, pow_mul, show (-1:ℤ)^2 = 1 by decide, one_pow, mul_one]
  by_cases h : n%2=1
  · simp [h]
  · have h0 : n%2 = 0 := by omega
    simp [h0]

open Classical in
theorem switch (w : Pairing L) {π : X → X → L} {a b : X} {A : I → I → ℕ}
    {B : X → X → ℕ} {k : ℕ} (s : X → X → ℤ)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (diag : ∀ x, B x x = 0)
    (lock : Locked π a b B k) (size : Fintype.card I ≤ k)
    (ok : ∀ x, (∑ y, B x y • π x y) = 0) (edge : B a b = 1) :
    moment w π s A - moment w π (flip s a b) A =
    2 * (Fintype.card L : ℤ)^Fintype.card I *
      ∑ f : I → X,
         if Fintype.card I = k ∧ Function.Injective f ∧ parity A f = B
         then phase A s f else 0 := by
  rw [evaluate, evaluate, ← mul_sub, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro f _
  rw [flip_phase, sign_of_parity]
  have iff := hit_iff w.two sym loop small diag lock size ok edge f
  by_cases hv : Valid A π f <;> by_cases hit : parity A f a b = 1
  all_goals
    simp only [← iff]
    unfold parity at *
    simp [hv, hit] <;> ring
end SRGAudit
