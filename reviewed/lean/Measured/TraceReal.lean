import TraceFrame
import SpectrumForms
open Finset Classical Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot Gram
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
set_option maxHeartbeats 1200000

lemma trace_star {X Y : Mx I} (hx : X.IsHermitian) (hy : Y.IsHermitian) (n : ℕ) :
    conj (((X*Y)^(n+1)).trace) = ((X*Y)^(n+1)).trace := by
  have h (k : ℕ) : (Y*X)^k * Y = Y * (X*Y)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ (X*Y),Matrix.mul_assoc,Matrix.mul_assoc,
        ← Matrix.mul_assoc ((Y*X)^k) Y,ih,Matrix.mul_assoc]
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_pow,
    conjTranspose_mul,hx.eq,hy.eq,pow_succ,←Matrix.mul_assoc,h,
    trace_mul_comm,←Matrix.mul_assoc,pow_succ']

lemma coeff_real (a : ℕ) {X Y : Mx I} (hx : X.IsHermitian) (hy : Y.IsHermitian) (n : ℕ) :
    conj (Gram.coeff a (X*Y) n) = Gram.coeff a (X*Y) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero]
    | succ n =>
      apply mul_left_cancel₀ (show ((n+1:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      rw [←map_natCast (starRingEnd ℂ) (n+1),←map_mul,coeff_succ,map_mul,
        map_natCast,map_sum,map_natCast,coeff_succ]
      exact congrArg (fun x : ℂ => (a:ℂ)*x) (sum_congr rfl fun j _ => by
        rw [map_mul, trace_star hx hy,ih (n-j) (by omega)])

theorem packet_real (a n : ℕ) {X : L → Mx I} (hx : ∀ l, (X l).IsHermitian)
    (u v : L → ℝ) :
    (⟪packet X v n, applyKernel (Slot.gram a) (packet X u n)⟫_ℂ).im = 0 := by
  simp only [packet, map_sum, map_smul, inner_sum, inner_smul_right, sum_inner, inner_smul_left,
    Complex.conj_ofReal,Complex.im_sum,Complex.im_ofReal_mul]
  apply sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro j _
  rw [coefficient_pair,(hx j).eq]
  have h := congrArg Complex.im (coeff_real a (hx i) (hx j) n)
  rw [Complex.conj_im] at h
  rw [show (Gram.coeff a (X i * X j) n).im = 0 by linarith,mul_zero]

#print axioms coeff_real
#print axioms packet_real
end PriorCheck.TraceGram
