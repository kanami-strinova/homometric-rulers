import GramDifferential
import GramShift
open Matrix Filter Finset
open scoped Topology
noncomputable section
namespace PriorCheck.Gram
open Wish
variable {I : Type} [Fintype I] [DecidableEq I]

lemma aux_succ (a : ℕ) (X : Mx I) (j n : ℕ) :
    iteratedDeriv (n+1) (aux a X j) 0 / (n+1).factorial =
      (X ^ (j+1)).trace * coeff a X (n+1) +
      iteratedDeriv n (aux a X (j+1)) 0 / n.factorial := by
  have hf : AnalyticAt ℂ (fun z => (X^(j+1)).trace * kernel a X z) 0 :=
    analyticAt_const.mul (anKernel _ _)
  have hg : AnalyticAt ℂ (fun z => z * aux a X (j+1) z) 0 :=
    analyticAt_id.mul (anAux _ _ _)
  rw [(aux_eq a X j).iteratedDeriv_eq (n+1),
    iteratedDeriv_add hf.contDiffAt hg.contDiffAt,
    iteratedDeriv_const_mul (anKernel a X).contDiffAt,iterated_shift n (anAux _ _ _),
    add_div,coeff,← mul_div_assoc,Nat.factorial_succ,Nat.cast_mul]
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

lemma aux_series (a : ℕ) (X : Mx I) (j n : ℕ) :
    iteratedDeriv n (aux a X j) 0 / n.factorial =
      ∑ k ∈ range (n+1), (X^(j+k+1)).trace * coeff a X (n-k) := by
  induction n generalizing j with
  | zero => simp [aux,coeff_zero,kernel]
  | succ n ih =>
    rw [aux_succ,ih,sum_range_succ' (n:=n+1)]
    simp only [add_zero, Nat.sub_zero,Nat.add_sub_add_right]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show j+1+i = j+(i+1) by omega]

theorem coeff_succ (a : ℕ) (X : Mx I) (n : ℕ) :
    (↑(n+1 : ℕ) : ℂ) * coeff a X (n+1) =
      a * ∑ j ∈ range (n+1), (X^(j+1)).trace * coeff a X (n-j) := by
  have hs := aux_series a X 0 n
  simp only [zero_add] at hs
  rw [← hs,coeff,iteratedDeriv_succ',(deriv_eq a X).iteratedDeriv_eq n,
    iteratedDeriv_const_mul (anAux a X 0).contDiffAt,Nat.factorial_succ,Nat.cast_mul]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
    mul_div_assoc]

#print axioms aux_series
#print axioms coeff_succ
end PriorCheck.Gram