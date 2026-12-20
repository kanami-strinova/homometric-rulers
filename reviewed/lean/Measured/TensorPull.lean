import WickSeries
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
set_option maxHeartbeats 600000

def ContractiveRows (U : J → I → ℝ) : Prop :=
  ∀ x : I → ℝ, ∑ j, (∑ i, U j i * x i)^2 ≤ ∑ i, (x i)^2

lemma transpose_bound {U : J → I → ℝ} (hu : ContractiveRows U) (v : J → ℝ) :
    ∑ i, (∑ j, U j i * v j)^2 ≤ ∑ j, (v j)^2 := by
  let w (i : I) := ∑ j, U j i * v j
  let z (j : J) := ∑ i, U j i * w i
  have eq : ∑ i, (w i)^2 = ∑ j, v j * z j := by
    simp only [z,mul_sum]
    rw [sum_comm (f:=fun j i => v j * (U j i * w i))]
    refine sum_congr rfl fun i _ => ?_
    rw [sq,show w i * w i = (∑ j, U j i * v j) * w i from rfl,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have a : 2 * (∑ j, v j * z j) ≤ (∑ j, (v j)^2) + (∑ j, (z j)^2) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (v j - z j)]
  have b : ∑ j, (z j)^2 ≤ ∑ i, (w i)^2 := hu w
  change ∑ i, (w i)^2 ≤ _
  linarith only [eq,a,b]

def pullTensor (U : J → I → ℝ) (A : Word J n → ℝ) (x : Word I n) : ℝ :=
  ∑ w, A w * ∏ k, U (w k) (x k)

lemma wordSum (F : Word I (n+1) → ℝ) :
    ∑ w, F w = ∑ i, ∑ x : Word I n, F (Fin.cons i x) := by
  let e : I × Word I n ≃ Word I (n+1) := Fin.consEquiv (fun _ => I)
  rw [← Fintype.sum_equiv e (F ∘ e) F (fun _ => rfl), Fintype.sum_prod_type]
  rfl

omit [Fintype I] in
lemma pull_head (U : J → I → ℝ) (A : Word J (n+1) → ℝ) (i : I) (x : Word I n) :
    pullTensor U A (Fin.cons i x) =
    ∑ j, U j i * pullTensor U (fun w : Word J n => A (Fin.cons j w)) x := by
  unfold pullTensor
  rw [wordSum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

/-- All tensor powers contract in Frobenius norm, for rectangular matrices
    and arbitrary ordered arrays, including the zeroth power. -/
theorem pull_bound {U : J → I → ℝ} (hu : ContractiveRows U) (A : Word J n → ℝ) :
    ∑ x, (pullTensor U A x)^2 ≤ ∑ w, (A w)^2 := by
  induction n with
  | zero => simp [pullTensor, Word, Fintype.sum_unique]
  | succ n ih =>
    rw [wordSum,wordSum (fun w => (A w)^2),sum_comm]
    simp only [pull_head]
    have b (x : Word I n) := transpose_bound hu
      (fun j => pullTensor U (fun w : Word J n => A (Fin.cons j w)) x)
    refine (sum_le_sum (fun x _ => b x)).trans ?_
    rw [sum_comm]
    exact sum_le_sum (fun j _ => ih (fun w => A (Fin.cons j w)))

theorem pull_evaluate (U : J → I → ℝ) (A : Word J n → ℝ) (h : I → ℝ) :
    ∑ x, pullTensor U A x * ∏ k, h (x k) =
      ∑ w, A w * ∏ k, (∑ i, U (w k) i * h i) := by
  simp only [pullTensor,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_sum (κ:=fun _ => I) (fun k i => U (w k) i * h i),mul_sum]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib,mul_assoc]

#print axioms pull_bound
#print axioms pull_evaluate
end PriorCheck.Wick