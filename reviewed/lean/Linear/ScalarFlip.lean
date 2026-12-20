import Tends
open Finset Classical
noncomputable section
namespace LinearCode.Gauss.Approx

abbrev Axis (n : ℕ) := Fin ((n+1)^2)
variable {n : ℕ}

def flip (i : Axis n) : Sample n ≃ Sample n where
  toFun b := fun j => if j = i then !(b j) else b j
  invFun b := fun j => if j = i then !(b j) else b j
  left_inv b := by funext j; by_cases h : j = i <;> simp [h]
  right_inv b := by funext j; by_cases h : j = i <;> simp [h]

lemma flip_sign (i : Axis n) (b : Sample n) : eps ((flip i b) i) = - eps (b i) := by
  simp [flip,eps]
  cases b i <;> norm_num

lemma eps_sq (b : Bool) : eps b ^ 2 = 1 := by cases b <;> norm_num [eps]

lemma flip_value (i : Axis n) (b : Sample n) :
    value n (flip i b) = value n b - 2 * step n * eps (b i) := by
  have h (j : Axis n) :
      step n * eps ((flip i b) j) =
      step n * eps (b j) - (if i = j then 2 * step n * eps (b i) else 0) := by
    by_cases h : i = j
    · subst j; rw [flip_sign,if_pos rfl]; ring
    · simp [flip,h,Ne.symm h]
  simp only [value,h,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]

def moment (n k : ℕ) := A n (fun x => x^k)

def mix (n j k : ℕ) : ℝ := (Fintype.card (Sample n) : ℝ)⁻¹ *
  ∑ b : Sample n, ∑ i : Axis n, step n ^ 2 * value n b ^ j * value n (flip i b) ^ k
def oddMix (n j k : ℕ) : ℝ := (Fintype.card (Sample n) : ℝ)⁻¹ *
  ∑ b : Sample n, ∑ i : Axis n, step n * eps (b i) * value n b ^ j * value n (flip i b) ^ k

lemma mass (n : ℕ) : (Fintype.card (Axis n) : ℝ) * step n ^ 2 = 1 := by
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,step,← mul_pow,
    mul_inv_cancel₀ (by positivity),one_pow]

lemma mix_zero (n j : ℕ) : mix n j 0 = moment n j := by
  simp only [mix,moment,A,pow_zero,mul_one,sum_const,card_univ,nsmul_eq_mul,←mul_assoc,mass,one_mul]

lemma odd_zero (n j : ℕ) : oddMix n j 0 = moment n (j+1) := by
  simp only [oddMix,moment,A,pow_zero,mul_one,← sum_mul]
  refine congrArg _ (sum_congr rfl ?_)
  intro b _
  change value n b * value n b ^ j = _
  rw [pow_succ,mul_comm]

lemma odd_swap (n j : ℕ) : oddMix n 0 j = -moment n (j+1) := by
  rw [←odd_zero]
  simp only [oddMix,pow_zero,one_mul,mul_one]
  rw [← mul_neg]
  simp only [← sum_neg_distrib]
  congr 1
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun (b : Sample n) (i : Axis n) =>
    -(step n * eps (b i) * value n b ^ j))]
  refine sum_congr rfl ?_
  intro i _
  rw [← Equiv.sum_comp (flip i) (fun b => -(step n * eps (b i) * value n b ^ j))]
  refine sum_congr rfl ?_
  intro b _
  rw [flip_sign]
  ring

lemma mix_step (n j k : ℕ) :
    mix n j (k+1) = mix n (j+1) k + (-2 * step n^2) * oddMix n j k := by
  unfold mix oddMix
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [pow_succ _ k,pow_succ _ j,flip_value]
  ring

lemma odd_step (n j k : ℕ) :
    oddMix n (j+1) k = oddMix n j (k+1) + 2 * mix n j k := by
  unfold oddMix mix
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [pow_succ _ k,pow_succ _ j,flip_value]
  ring_nf
  simp only [eps_sq,one_mul,mul_one,sub_add_cancel]

#print axioms mix_step
#print axioms odd_step
#print axioms odd_swap
end LinearCode.Gauss.Approx
