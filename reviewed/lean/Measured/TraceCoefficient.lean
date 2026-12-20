import TraceRec
import TracePair
import GramTrace
open Finset Equiv Classical Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PriorCheck.TraceGram
open Slot Wish Gram
variable {D : Type} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 900000

theorem coefficient_total (a : ℕ) (A : Mx D) (n : ℕ) :
    normTotal a A n = coeff a A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [normTotal,total_zero,coeff_zero]
    | succ n =>
      have ne : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply mul_left_cancel₀ ne
      rw [trace_recurrence,coeff_succ]
      congr 1
      have e : (fun u v : D => propDecidable (u = v)) = (inferInstance : DecidableEq D) :=
        Subsingleton.elim _ _
      rw [e]
      exact sum_congr rfl fun i _ => congrArg ((A^(i+1)).trace * ·) (ih (n-i) (by omega))

/-- The actual Taylor coefficient of the inverse determinant equals the
    pairing with the cycle-weighted row permutation sum in every degree. -/
theorem coefficient_pair (a : ℕ) (X Y : Mx D) (n : ℕ) :
    ⟪purePower (Fin n) Y, applyKernel (gram a) (purePower (Fin n) X)⟫_ℂ =
      coeff a (X * Yᴴ) n := by
  rw [pairing,←coefficient_total,normTotal,div_eq_mul_inv,mul_comm]

theorem hermitian_pair (a : ℕ) (X Y : Mx D) (hy : Y.IsHermitian) (n : ℕ) :
    ⟪purePower (Fin n) Y, applyKernel (gram a) (purePower (Fin n) X)⟫_ℂ =
      iteratedDeriv n (fun z : ℂ => (1 - z • (X*Y)).det⁻¹ ^ a) 0 / n.factorial := by
  rw [coefficient_pair,hy.eq]; rfl

#print axioms coefficient_total
#print axioms coefficient_pair
#print axioms hermitian_pair
end PriorCheck.TraceGram