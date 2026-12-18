import Prefix
import Durfee

open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

abbrev State (b : ℕ) := Fin b → ℤ
abbrev Wave (b : ℕ) := State b → ℝ

def down (a : State b) (i : Fin b) : State b :=
  fun j => a j - if i = j then 1 else 0

lemma down_comm (a : State b) (i j : Fin b) : down (down a i) j = down (down a j) i := by
  ext k
  simp only [down]
  ring

def step (c : ℤ) (f : Wave b) : Wave b :=
  fun a => ∑ i, if c < a i then f (down a i) else 0

def all (f : Wave b) : Wave b := fun a => ∑ i, f (down a i)
def move (s : Finset (Fin b)) (f : Wave b) : Wave b := fun a => ∑ i ∈ s, f (down a i)

def run (T : Wave b → Wave b) (f : Wave b) : ℕ → Wave b
  | 0 => f
  | n+1 => T (run T f n)

lemma run_ext (T : Wave b → Wave b) (f : Wave b) (n : ℕ) :
    run T f (n+1) = run T (T f) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T ih

lemma commute (s : Finset (Fin b)) (f : Wave b) :
    all (move s f) = move s (all f) := by
  ext a
  unfold all move
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg f (down_comm a j i)

lemma powers (s : Finset (Fin b)) (f : Wave b) (n : ℕ) :
    run all (move s f) n = move s (run all f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,commute]; rfl

lemma pascal (n j : ℕ) : coeff (n+1) (j+1) = coeff n j - coeff n (j+1) := by
  unfold coeff
  rw [Nat.choose_succ_succ,Nat.cast_add, Nat.succ_sub_succ_eq_sub]
  by_cases e : j+1 ≤ n
  · rw [show n-j = n-(j+1)+1 by omega,pow_succ]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<j+1), Nat.cast_zero]; ring

lemma pascal_sum (n : ℕ) (v : ℕ → ℝ) :
    (∑ j ∈ range (n+2), coeff (n+1) j * v j) =
    (∑ j ∈ range (n+1), coeff n j * v (j+1)) - (∑ j ∈ range (n+1), coeff n j * v j) := by
  rw [sum_range_succ']
  simp only [pascal,sub_mul,sum_sub_distrib]
  have e := sum_range_succ' (fun j => coeff n j * v j) (n+1)
  rw [sum_range_succ, show coeff n (n+1) = 0 by simp [coeff,Nat.choose_eq_zero_of_lt]] at e
  have a : coeff (n+1) 0 = - coeff n 0 := by simp [coeff,pow_succ]
  rw [a]; linarith

def alt (T : Wave b → Wave b) (f : Wave b) (n : ℕ) : Wave b :=
  fun a => ∑ j ∈ range (n+1), coeff n j * run all (run T f j) (n-j) a

lemma alt_rec (T : Wave b → Wave b) (f : Wave b) (n : ℕ) (a : State b) :
    alt T f (n+1) a = alt T (T f) n a - all (alt T f n) a := by
  unfold alt
  rw [pascal_sum]
  simp only [Nat.succ_sub_succ_eq_sub, run_ext T]
  congr 1
  unfold all
  rw [sum_comm (s := univ) (t := range (n+1))]
  refine sum_congr rfl ?_
  intro j hj
  rw [show n+1-j = n-j+1 by have := mem_range.mp hj;omega,←mul_sum]
  rfl

lemma alt_move (s : Finset (Fin b)) (f : Wave b) (n : ℕ) (a : State b) :
    alt (move s) f (n+1) a = -∑ i ∈ sᶜ, alt (move s) f n (down a i) := by
  rw [alt_rec]
  have e : alt (move s) (move s f) n a = ∑ i ∈ s, alt (move s) f n (down a i) := by
    unfold alt
    rw [sum_comm (s := s) (t := range (n+1))]
    refine sum_congr rfl ?_
    intro j _
    rw [← run_ext,show run (move s) f (j+1) = move s (run (move s) f j) by rfl,powers,←mul_sum];rfl
  rw [e]
  unfold all
  rw [← sum_add_sum_compl s]
  ring

end PriorCheck.Walk
