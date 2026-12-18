import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace RowCov

variable {α β : Type} (U : Finset α) (I : Finset β)
abbrev Matrix (α : Type) := α → α → ℝ
def bil (C : Matrix α) (x y : α → ℝ) :=
  ∑ i ∈ U, ∑ j ∈ U, C i j * x i * y j
def energy (x : α → ℝ) := ∑ i ∈ U, (x i)^2
def total (x : β → α → ℝ) := fun u => ∑ i ∈ I, x i u
def diff (x : β → α → ℝ) (i j : β) := fun u => x i u - x j u
variable [DecidableEq β]
def block (C E : Matrix α) (x : β → α → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, bil U (if i=j then C else E) (x i) (x j)

omit [DecidableEq β] in
lemma total_bil (C : Matrix α) (x : β → α → ℝ) :
    bil U C (total I x) (total I x) =
    ∑ i ∈ I, ∑ j ∈ I, bil U C (x i) (x j) := by
  simp only [bil,total,mul_sum,sum_mul]
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm]



lemma block_eq (C E : Matrix α) (x : β → α → ℝ) :
    block U I C E x =
    (∑ i ∈ I, (bil U C (x i) (x i) - bil U E (x i) (x i))) +
      bil U E (total I x) (total I x) := by
  rw [block,total_bil,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have aux (j : β) :
      bil U (if i=j then C else E) (x i) (x j) =
      (if j=i then bil U C (x i) (x i) - bil U E (x i) (x i) else 0) +
      bil U E (x i) (x j) := by
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]
  simp only [aux,sum_add_distrib,sum_ite_eq',if_pos hi]

omit [DecidableEq β] in
lemma scatter (C : Matrix α) (x : β → α → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, bil U C (diff x i j) (diff x i j)) =
    2 * ((I.card:ℝ) * ∑ i ∈ I, bil U C (x i) (x i)) -
    2 * bil U C (total I x) (total I x) := by
  have e (i j : β) :
      bil U C (diff x i j) (diff x i j) =
        bil U C (x i) (x i) - bil U C (x i) (x j) -
        bil U C (x j) (x i) + bil U C (x j) (x j) := by
    simp only [bil,diff,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib, sum_const, nsmul_eq_mul,←mul_sum,total_bil]
  rw [sum_comm (f:=fun i j => bil U C (x j) (x i))]
  ring

omit [DecidableEq β] in
lemma scatter_sq (x : β → α → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, energy U (diff x i j)) =
    2 * ((I.card:ℝ) * ∑ i ∈ I, energy U (x i)) -
    2 * energy U (total I x) := by
  classical
  let C : Matrix α := fun i j => if i = j then 1 else 0
  have diag (y : α → ℝ) : bil U C y y = energy U y := by
    refine sum_congr rfl fun i hi => ?_
    simp [C,ite_mul,hi,sq]
  simpa only [diag] using scatter U I C x



/-- C and E are the common diagonal and off-diagonal covariance blocks.
P times the constant-row form equals the covariance of the row sum. -/
theorem contraction (C E : Matrix α) (P q : ℝ) (rows : (I.card:ℝ) = P)
    (hp : 1 < P)
    (diag : ∀ u, P * bil U C u u ≤ q * energy U u)
    (sumpos : ∀ u, 0 ≤ bil U C u u + (P-1) * bil U E u u)
    (sumcap : ∀ u, (P-1) * (bil U C u u + (P-1) * bil U E u u) ≤ q * energy U u)
    (x : β → α → ℝ) :
    (P-1)*block U I C E x ≤ q * ∑ i ∈ I, energy U (x i) := by
  have qform (u : α → ℝ) :
      (P-1)*(bil U C u u - bil U E u u) ≤ q * energy U u := by
    linarith only [diag u,sumpos u]
  have t := sum_le_sum (s:=I) (fun i _ => sum_le_sum (s:=I) (fun j _ => qform (diff x i j)))
  simp only [←mul_sum,sum_sub_distrib,scatter,scatter_sq,rows] at t
  rw [block_eq,sum_sub_distrib]
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < 2*P)
  linarith only [t,sumcap (total I x)]

theorem scaled (C E : Matrix α) (q t : ℝ) (hp : 1 < (I.card:ℝ))
    (ht : t^2 * q = I.card - 1)
    (diag : ∀ u, I.card * bil U C u u ≤ q * energy U u)
    (sumpos : ∀ u, 0 ≤ bil U C u u + (I.card-1:ℝ) * bil U E u u)
    (sumcap : ∀ u, (I.card-1:ℝ) * (bil U C u u + (I.card-1:ℝ) * bil U E u u) ≤ q * energy U u)
    (x : β → α → ℝ) :
    t^2*block U I C E x ≤ ∑ i ∈ I, energy U (x i) := by
  have h := contraction U I C E _ q rfl hp diag sumpos sumcap x
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
    congrArg (fun z => z * ∑ i ∈ I, energy U (x i)) ht]

#print axioms block_eq
#print axioms scatter
#print axioms contraction
#print axioms scaled
end RowCov
