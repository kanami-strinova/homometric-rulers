import SliceMask
open Finset
namespace Chol.Packed
open Cert Bellman
variable {g : Rows} {b z i n x : Nat} {T : Finset Nat}

lemma Lane.mat_bit (a : Lane b z i T) (s : Sym (edge g)) (k u v : Nat) :
    (mat g b z k u v).testBit i = true ↔ residual (edge g) (T ∩ range k) u v := by
  induction k generalizing u v with
  | zero =>
    by_cases h : (g u).testBit v = true <;>
      simp [mat,edge,residual,ones_bit,a.below,h]
  | succ k ih =>
    rw [mat,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
        Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,a.flags_bit,ih,ih,ih]
    by_cases hk : k ∈ T
    · have e : T ∩ range (k+1) = insert k (T ∩ range k) := by
        ext j
        rw [range_add_one]
        simp only [mem_inter,mem_insert]
        by_cases he : j = k <;> simp [he,hk]
      rw [e,residual_insert s (by simp)]
      simp [elim,hk]
    · have e : T ∩ range (k+1) = T ∩ range k := by
        ext j
        rw [range_add_one]
        by_cases he : j = k <;> simp [he,hk]
      simp [e,hk]

def adj (g : Rows) (b z n x j : Nat) :=
  if j = x then 0 else mat g b z n x j &&& (ones b ^^^ flags b z j)

lemma Lane.adj_bit (a : Lane b z i T) (s : Sym (edge g))
    (sub : T ⊆ range n) (x j : Nat) :
    (adj g b z n x j).testBit i = true ↔
      j ≠ x ∧ j ∉ T ∧ residual (edge g) T x j := by
  have h := a.mat_bit s n x j
  rw [inter_eq_left.mpr sub] at h
  have u := a.flags_bit j
  unfold adj
  by_cases e : j = x
  · simp [e]
  · rw [if_neg e,Nat.testBit_and,Nat.testBit_xor,ones_bit]
    cases hf : (flags b z j).testBit i <;> simp [hf] at u <;>
      simp [h,e,a.below,u]

lemma count_lanes (i : Nat) (p : Nat → Nat) (l : List Nat) :
    read i (l.foldr (fun j w => inc (p j) w) []) =
      (l.filter (fun j => (p j).testBit i)).length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons,read_inc,ih]
    cases h : (p j).testBit i <;> simp [h,Nat.add_comm]

theorem Lane.degree_exact (a : Lane b z i T) (s : Sym (edge g))
    (sub : T ⊆ range n) (x : Nat) :
    read i (degree g b z n x) = (nb (residual (edge g) T) (range n \ T) x).card := by
  let p := fun j => (adj g b z n x j).testBit i
  have e : ((List.range n).filter p).toFinset = nb (residual (edge g) T) (range n \ T) x := by
    ext j
    simp [p,a.adj_bit s sub,and_left_comm,and_assoc,and_comm]
  rw [← e,List.toFinset_card_of_nodup (List.nodup_range.filter p)]
  exact count_lanes i (adj g b z n x) (List.range n)

def label (L : Table) (b : Nat) (T : Finset Nat) :=
  read (mask T % 2^b) (L (mask T / 2^b))

lemma Lane.read_here (a : Lane b z i T) (L : Table) : read i (L z) = label L b T := by
  rw [label,a.val.1,a.val.2]

lemma Lane.read_next (a : Lane b z i T) (hx : x ∉ T) (L : Table) :
    read i (next L b z x) = label L b (insert x T) := by
  unfold next
  split
  next lo => rw [read_shift]; exact (a.addlow hx lo).read_here L
  next hi => exact (a.addhigh hx (Nat.le_of_not_gt hi)).read_here L

#print axioms Lane.degree_exact
#print axioms Lane.read_next
end Chol.Packed