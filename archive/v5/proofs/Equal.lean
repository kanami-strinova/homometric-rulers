import Uniform
open Finset Rectangle
noncomputable section
namespace Joint.Runs

/-- Left endpoints. In particular, at lag zero this is the entire design. -/
def starts (A : Finset ℤ) (h : ℕ) := A.filter fun x => x + (h:ℤ) ∈ A

lemma pairSum (A : Finset ℤ) (d : ℕ) :
    ∑ i ∈ Pos d, ((starts A i).card:ℝ) ≤ (A.card:ℝ)^2 := by
  have b : ∑ i ∈ Pos d, (starts A i).card ≤ A.card ^ 2 := by
    unfold starts
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ A, A.card := by
        apply sum_le_sum
        intro x _
        rw [← card_filter]
        refine card_le_card_of_injOn (fun i : ℕ => x+(i:ℤ)) ?_ ?_
        · intro i hi
          exact (mem_filter.mp hi).2
        · intro i _ j _ e
          dsimp at e
          omega
      _ = _ := by simp [sq]
  exact_mod_cast b

def corr (δ : ℝ) (t : ℤ) : ℝ :=
  if t=0 then 1 else if |t|=1 then -(1-δ)/2 else 0

def wick (δ : ℝ) (h t : ℤ) : ℝ :=
  corr δ t ^ 2 + corr δ (t+h)*corr δ (t-h)

def uniformRisk (A : Finset ℤ) (δ : ℝ) (h : ℕ) :=
  (∑ x ∈ starts A h, ∑ y ∈ starts A h, wick δ h (x-y)) /
      ((starts A h).card:ℝ)^2

lemma corr_abs {δ : ℝ} (hn : 0 ≤ δ) (hx : δ ≤ 1) (t : ℤ) :
    |corr δ t| ≤ 1 := by
  unfold corr
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma off_zero (δ : ℝ) (t : ℤ) (ht : t < -1 ∨ 1 < t) : corr δ t = 0 := by
  have h : |t| ≠ 1 := by rw [abs_eq_max_neg]; omega
  simp [corr,show t ≠ 0 by omega,h]

lemma wick_le {δ : ℝ} (hn : 0 ≤ δ) (hx : δ ≤ 1) (h : ℕ) (x y : ℤ) :
    wick δ h (x-y) ≤ (if y=x-1 then 2 else 0) +
        (if y=x then 2 else 0) + (if y=x+1 then 2 else 0) := by
  have p (t z : ℤ) : corr δ t * corr δ z ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (corr_abs hn hx t) (corr_abs hn hx z)
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  have w : wick δ h (x-y) ≤ 2 := by
    unfold wick
    rw [sq]
    linarith [p (x-y) (x-y),p (x-y+h) (x-y-h)]
  by_cases a : y = x-1
  · rw [if_pos a,if_neg (by omega),if_neg (by omega)]
    linarith
  by_cases b : y = x
  · rw [if_neg a,if_pos b,if_neg (by omega)]
    linarith
  by_cases c : y = x+1
  · rw [if_neg a,if_neg b,if_pos c]
    linarith
  rw [if_neg a,if_neg b,if_neg c]
  unfold wick
  rw [off_zero δ (x-y) (by omega)]
  by_cases e : 1 < x-y
  · rw [off_zero δ (x-y+h) (by omega)]
    norm_num
  · rw [off_zero δ (x-y-h) (by omega)]
    norm_num

lemma uniform_le {δ : ℝ} (hn : 0 ≤ δ) (hx : δ ≤ 1) (A : Finset ℤ) (h : ℕ)
    (hm : 1 ≤ ((starts A h).card:ℝ)) :
    uniformRisk A δ h ≤ 8/((starts A h).card:ℝ) := by
  let S := starts A h
  have single (z : ℤ) : ∑ y ∈ S, (if y=z then (2:ℝ) else 0) ≤ 2 := by
    by_cases hz : z ∈ S <;> simp [hz]
  have b : (∑ x ∈ S, ∑ y ∈ S, wick δ h (x-y)) ≤ ∑ _x ∈ S, (8:ℝ) := by
    apply sum_le_sum
    intro x _
    apply (sum_le_sum (s:=S) (fun y _ => wick_le hn hx h x y)).trans
    rw [sum_add_distrib,sum_add_distrib]
    linarith [single (x-1), single x, single (x+1)]
  rw [sum_const,nsmul_eq_mul] at b
  have hp : 0 < ((starts A h).card:ℝ) := by linarith
  unfold uniformRisk
  rw [div_le_iff₀ (by positivity)]
  apply b.trans
  unfold S
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ hp.ne',mul_comm]

#print axioms pairSum
#print axioms uniform_le
end Joint.Runs
