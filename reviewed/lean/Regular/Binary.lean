import Character
import Mathlib.Algebra.Group.Pi.Basic
open Finset
noncomputable section
namespace SRGAudit
inductive Bit | z | o deriving DecidableEq
open Bit
instance : Fintype Bit := ⟨{z,o},by intro x;cases x <;> simp⟩
def xorB : Bit → Bit → Bit
| z,x => x
| o,z => o
| o,o => z
instance : Zero Bit := ⟨z⟩
instance : Add Bit := ⟨xorB⟩
instance : Neg Bit := ⟨id⟩
instance : AddCommGroup Bit where
  add_assoc := by intro a b c;cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b;cases a <;> cases b <;> rfl
  add_zero := by intro a;cases a <;> rfl
  zero_add := by intro a;cases a <;> rfl
  neg_add_cancel := by intro a;cases a <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

def ch : Bit → Bit → ℤ
| o,o => -1
| _,_ => 1

lemma ch_add (a b c : Bit) : ch a (b+c) = ch a b * ch a c := by
  cases a <;> cases b <;> cases c <;> decide

def bits (J : Type) [Fintype J] [DecidableEq J] : Pairing (J → Bit) where
  χ x y := ∏ j, ch (x j) (y j)
  two z := by funext j; change z j + z j = (0:Bit);cases z j <;> rfl
  symm x y := by
    apply prod_congr rfl
    intro j _
    cases x j <;> cases y j <;> rfl
  zero x := by
    apply prod_eq_one
    intro j _
    change ch (x j) Bit.z = 1
    cases x j <;> rfl
  add := by
    intro x y z
    simp only [Pi.add_apply,ch_add,prod_mul_distrib]
  detects := by
    intro v h
    obtain ⟨j,hj⟩ : ∃ j, v j = o := by
      by_contra no
      apply h
      funext i
      change v i = Bit.z
      cases hh : v i with
      | z => rfl
      | o => exact (no ⟨i,hh⟩).elim
    refine ⟨fun i => if i = j then o else Bit.z, ?_⟩
    rw [prod_eq_single j]
    · simp [hj,ch]
    · intro b _ hb
      simp [hb,ch]
    · simp

theorem order (m : ℕ) : Fintype.card (Fin m → Bit) = 2^m := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Bit = 2 by decide]
end SRGAudit
