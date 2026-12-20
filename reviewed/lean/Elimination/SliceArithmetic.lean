import Slice
namespace Chol.Packed

def read (i : Nat) : W → Nat
  | [] => 0
  | a::l => (a.testBit i).toNat + 2 * read i l

variable (i : Nat)
lemma read_inc (a : Nat) (l : W) : read i (inc a l) = (a.testBit i).toNat + read i l := by
  induction l generalizing a with
  | nil =>
    by_cases e : a = 0 <;> simp [inc,read,e]
  | cons b l ih =>
    rw [inc,read,read,ih,Nat.testBit_and,Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> simp
    omega

lemma read_plus (l r : W) : read i (plus l r) = read i l + read i r := by
  induction l generalizing r with
  | nil => simp [plus,read]
  | cons a l ih =>
    cases r with
    | nil => simp [plus,read]
    | cons b r =>
      rw [plus,read,read,read,read_inc,ih,Nat.testBit_and,Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> simp <;> omega

lemma read_and (l : W) (b : Nat) :
    read i (l.map (· &&& b)) = if b.testBit i then read i l else 0 := by
  induction l with
  | nil => simp [read]
  | cons a l ih =>
    rw [List.map_cons,read,read,ih,Nat.testBit_and]
    cases b.testBit i <;> simp

lemma read_times (l r : W) : read i (times l r) = read i l * read i r := by
  induction r with
  | nil => simp [times,read]
  | cons b r ih =>
    rw [times,read_plus,read_and,read,read,ih,Nat.mul_add,Nat.mul_left_comm (read i l) 2]
    cases b.testBit i <;> simp

lemma read_shift (l : W) (k : Nat) : read i (l.map (· >>> k)) = read (k+i) l := by
  induction l <;> simp_all [read,Nat.testBit_shiftRight]

lemma read_pad (l : W) (n : Nat) : read i (l ++ List.replicate n 0) = read i l := by
  induction l with
  | nil => induction n <;> simp_all [read,List.replicate_succ]
  | cons a l ih => simp [read,ih]

lemma compare_bit (m : Nat) (hm : m.testBit i = true) (l r : W) (c : Nat)
    (h : r.length ≤ l.length) :
    (cmp m l r c).testBit i = false ↔ read i r + (c.testBit i).toNat ≤ read i l := by
  induction l generalizing r c with
  | nil =>
    have hr : r = [] := by simpa using h
    subst r
    cases hc : c.testBit i <;> simp [cmp,read,hc]
  | cons a l ih =>
    have hh : r.tail.length ≤ l.length := by simp at h; simp; omega
    rw [cmp,ih _ _ hh,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,
      Nat.testBit_xor,Nat.testBit_xor,hm]
    have er : read i r = ((r.headD 0).testBit i).toNat + 2 * read i r.tail := by
      cases r <;> simp [read]
    rw [er,read]
    cases a.testBit i <;> cases (r.headD 0).testBit i <;> cases c.testBit i <;> simp <;> omega

lemma bad_bit (m : Nat) (hm : m.testBit i = true) (l r : W) :
    (bad m l r 0).testBit i = false ↔ read i r ≤ read i l := by
  rw [bad,compare_bit i m hm _ _ _ (by simp),read_pad]
  simp

#print axioms read_times
#print axioms bad_bit
end Chol.Packed