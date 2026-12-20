import SliceArithmetic
open Finset
namespace Chol.Packed
def mask (T : Finset Nat) : Nat := ∑ x ∈ T, 2^x

lemma insert_bits {a x : Nat} (h : a.testBit x = false) (j : Nat) :
    (2^x + a).testBit j = (decide (j=x) || a.testBit j) := by
  let r := a % 2^(x+1)
  let q := a / 2^(x+1)
  have e : 2^(x+1)*q + r = a := Nat.div_add_mod .. 
  have ht : r < 2^(x+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : r < 2^x := by
    by_contra! hn
    have h0 : r.testBit x = false := by simp [r,h]
    have h1 : r-2^x < 2^x := by rw [pow_succ] at ht; omega
    have k := Nat.testBit_two_pow_add_eq (r-2^x) x
    rw [Nat.add_sub_of_le hn,Nat.testBit_lt_two_pow h1,h0] at k
    contradiction
  have lt : 2^x+r < 2^(x+1) := by rw [pow_succ]; omega
  rw [← e, Nat.add_left_comm, Nat.testBit_two_pow_mul_add q lt,
    Nat.testBit_two_pow_mul_add q ht]
  by_cases hj : j = x
  · subst j
    simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hl]
  by_cases hlt : j < x+1
  · simp [hj,hlt,Nat.testBit_two_pow_add_gt (show j < x by omega)]
  · simp [hj,hlt]

lemma mask_insert {T : Finset Nat} {x : Nat} (hx : x ∉ T) :
    mask (insert x T) = 2^x + mask T := sum_insert hx

lemma mask_mem (T : Finset Nat) (x : Nat) :
    (mask T).testBit x = true ↔ x ∈ T := by
  induction T using Finset.induction_on generalizing x with
  | empty => simp [mask]
  | @insert a S ha ih =>
    have e : (mask S).testBit a = false := by by_contra! no; exact ha ((ih a).mp (Bool.eq_true_of_not_eq_false no))
    rw [mask_insert ha,insert_bits e]
    simp [ih]

lemma mask_range (n : Nat) : mask (range n) + 1 = 2^n := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    rw [range_add_one,mask_insert (by simp),pow_succ]
    omega

lemma mask_lt {T : Finset Nat} {n : Nat} (h : T ⊆ range n) : mask T < 2^n := by
  have hm : mask T ≤ mask (range n) := Nat.le_of_testBit fun j hj =>
    (mask_mem _ _).mpr (h ((mask_mem _ _).mp hj))
  have e := mask_range n
  omega

lemma ones_bit {b i : Nat} : (ones b).testBit i = decide (i < 2^b) := by
  simp [ones,Nat.shiftLeft_eq]

lemma stripe_bit {b x : Nat} (hx : x < b) (i : Nat) :
    (stripe b x).testBit i = (decide (i < 2^b) && i.testBit x) := by
  induction b generalizing i with
  | zero => omega
  | succ b ih =>
    rw [stripe,pow_succ]
    split
    next eq =>
      subst x
      rw [Nat.testBit_shiftLeft,ones_bit]
      by_cases lo : i < 2^b
      · simp [Nat.testBit_lt_two_pow lo,show ¬i ≥ 2^b by omega]
      by_cases hi : i < 2^b*2
      · have sm : i-2^b < 2^b := by omega
        have u := Nat.testBit_two_pow_add_eq (i-2^b) b
        rw [Nat.add_sub_of_le (by omega),Nat.testBit_lt_two_pow sm] at u
        simp [hi,sm,u,show i ≥ 2^b by omega]
      · simp [hi,show ¬i-2^b < 2^b by omega]
    next ne =>
      have lt : x < b := by omega
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih lt,ih lt]
      by_cases lo : i < 2^b
      · simp [lo,show ¬i ≥ 2^b by omega,show i < 2^b*2 by omega]
      have ge : i ≥ 2^b := by omega
      have u := Nat.testBit_two_pow_add_gt lt (i-2^b)
      rw [Nat.add_sub_of_le ge] at u
      simp [lo,ge,u,show i-2^b < 2^b ↔ i < 2^b*2 by omega]

structure Lane (b z i : Nat) (T : Finset Nat) : Prop where
  below : i < 2^b
  encode : mask T = 2^b*z + i

variable {b z i n x : Nat} {T : Finset Nat}
lemma Lane.flags_bit (a : Lane b z i T) (x : Nat) :
    (flags b z x).testBit i = true ↔ x ∈ T := by
  rw [← mask_mem,a.encode,Nat.testBit_two_pow_mul_add z a.below]
  unfold flags
  by_cases hx : x < b
  · simp [hx,stripe_bit hx,a.below]
  · cases e : z.testBit (x-b) <;> simp [hx,e,ones_bit,a.below]

lemma Lane.val (a : Lane b z i T) :
    mask T / 2^b = z ∧ mask T % 2^b = i := by
  rw [a.encode,Nat.add_comm]
  simp [Nat.add_mul_div_left,Nat.two_pow_pos,Nat.div_eq_of_lt a.below,Nat.mod_eq_of_lt a.below]

lemma Lane.addlow (a : Lane b z i T) (hx : x ∉ T) (lo : x < b) :
    Lane b z (2^x+i) (insert x T) := by
  have hf : (mask T).testBit x = false := by by_contra! no; exact hx ((mask_mem T x).mp (Bool.eq_true_of_not_eq_false no))
  rw [a.encode,Nat.testBit_two_pow_mul_add z a.below,if_pos lo] at hf
  refine ⟨?_, by rw [mask_insert hx,a.encode,Nat.add_left_comm]⟩
  have mid : 2^x ≤ 2^b := Nat.pow_le_pow_right (by decide) lo.le
  apply Nat.lt_of_not_ge
  intro no
  have small : 2^x+i - 2^b < 2^b := by have := a.below; omega
  have ne := Nat.testBit_two_pow_add_eq (2^x+i-2^b) b
  rw [Nat.add_sub_of_le no,Nat.testBit_lt_two_pow small,insert_bits hf] at ne
  simp [show b ≠ x by omega, Nat.testBit_lt_two_pow a.below] at ne

lemma Lane.addhigh (a : Lane b z i T) (hx : x ∉ T) (hi : b ≤ x) :
    Lane b (2^(x-b)+z) i (insert x T) := by
  refine ⟨a.below,?_⟩
  rw [mask_insert hx,a.encode,Nat.mul_add,← pow_add,Nat.add_sub_of_le hi,Nat.add_assoc]

#print axioms mask_mem
#print axioms Lane.flags_bit
#print axioms Lane.addlow
end Chol.Packed