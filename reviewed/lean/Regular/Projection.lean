import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators
noncomputable section
namespace SRGAudit

variable {I X L : Type} [Fintype I] [Fintype X] [DecidableEq X]
variable [AddCommGroup L]

/-- Push forward ordered adjacency multiplicities. No simplicity assumption. -/
def push (A : I → I → ℕ) (f : I → X) (x y : X) : ℕ :=
  ∑ i, ∑ j, if f i = x ∧ f j = y then A i j else 0

def parity (A : I → I → ℕ) (f : I → X) (x y : X) : ℕ :=
  push A f x y % 2

def localRow (A : I → I → ℕ) (π : X → X → L) (f : I → X) (i : I) :=
  ∑ j, A i j • π (f i) (f j)

def Valid (A : I → I → ℕ) (π : X → X → L) (f : I → X) :=
  ∀ i, localRow A π f i = 0

lemma total_nsmul {Y : Type} (s : Finset Y) (g : Y → ℕ) (v : L) :
    (∑ y ∈ s, g y) • v = ∑ y ∈ s, g y • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_nsmul]
  | @insert i s hi ih => rw [sum_insert hi, add_nsmul, ih, sum_insert hi]

lemma push_row (A : I → I → ℕ) (f : I → X) (g : X → L) (x : X) :
    (∑ y, push A f x y • g y) =
    ∑ i, if f i = x then ∑ j, A i j • g (f j) else 0 := by
  unfold push
  simp only [total_nsmul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  by_cases hi : f i = x
  · simp only [hi, true_and, if_true]
    refine sum_congr rfl ?_
    intro j _
    rw [sum_eq_single (f j)]
    · simp
    · intro y _ h
      simp [Ne.symm h, zero_nsmul]
    · simp
  · simp [hi, zero_nsmul]

lemma parity_smul (h2 : ∀ l : L, l+l=0) (n : ℕ) (v : L) :
    (n%2) • v = n • v := by
  have hz : 2 • v = 0 := by simpa only [two_nsmul] using h2 v
  conv => rhs; lhs; rw [← Nat.mod_add_div n 2]
  rw [add_nsmul, mul_nsmul, hz, nsmul_zero, add_zero]

theorem project (h2 : ∀ l : L, l+l=0) (A : I → I → ℕ)
    (π : X → X → L) (f : I → X) (hf : Valid A π f) (x : X) :
    (∑ y, parity A f x y • π x y) = 0 := by
  simp only [parity, parity_smul h2]
  rw [push_row]
  refine sum_eq_zero ?_
  intro i _
  by_cases h : f i = x
  · rw [if_pos h, ← h]
    exact hf i
  · simp [h]

omit [Fintype X] in
lemma parity_symm (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i)
    (f : I → X) (x y : X) : parity A f x y = parity A f y x := by
  unfold parity push
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [sym i j, and_comm]

omit [Fintype X] in
lemma parity_zero (A : I → I → ℕ) (f : I → X) (x y : X)
    (h : x ∉ univ.image f) : parity A f x y = 0 := by
  have hx : ∀ i, f i ≠ x := by simpa using h
  simp [parity, push, hx]

omit [Fintype X] in
lemma pull (A : I → I → ℕ) (f : I → X) (hf : Function.Injective f)
    (i j : I) : push A f (f i) (f j) = A i j := by
  classical
  unfold push
  rw [sum_eq_single i]
  · simp [hf.eq_iff]
  · intro b _ hb
    simp [hf.eq_iff, hb]
  · simp

omit [Fintype X] in
lemma pull_parity (A : I → I → ℕ) (small : ∀ i j, A i j < 2)
    (f : I → X) (hf : Function.Injective f) (i j : I) :
    parity A f (f i) (f j) = A i j := by
  rw [parity, pull A f hf, Nat.mod_eq_of_lt (small i j)]

lemma recover_valid (A : I → I → ℕ) (f : I → X) (π : X → X → L)
    (hf : Function.Injective f) (h2 : ∀ l : L, l+l=0)
    (hs : ∀ x, (∑ y, parity A f x y • π x y) = 0) : Valid A π f := by
  classical
  intro i
  specialize hs (f i)
  simp only [parity, parity_smul h2, push_row, hf.eq_iff, sum_ite_eq',
    mem_univ, if_true] at hs
  exact hs

end SRGAudit
