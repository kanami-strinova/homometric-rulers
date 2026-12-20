import NormalShift
import WickProduct

/- Coordinate derivatives of the actual Gaussian mean-shift likelihood. -/
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Shift
set_option maxHeartbeats 700000

def jet (x : ℝ) (n : ℕ) (t : ℝ) := W 1 n (x-t) * ell t x

lemma jet_succ (x : ℝ) (n : ℕ) (t : ℝ) :
    jet x (n+1) t = (x-t) * jet x n t - n * jet x (n-1) t := by
  unfold jet
  rw [raising]
  ring

lemma jet_deriv (x : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (jet x n) (jet x (n+1) t) t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero =>
      have h := (((hasDerivAt_id' t).mul_const x).sub
        ((hasDerivAt_pow 2 t).div_const 2)).exp
      have e : jet x 0 = fun u => Real.exp (u*x-u^2/2) := by
        funext u
        simp [jet,W,ell]
      rw [e]
      convert h using 1
      simp [jet,W,ell]
      ring
    | succ n =>
      have a := (((hasDerivAt_id' t).const_sub x).mul (ih n (by omega) t)).sub
        ((ih (n-1) (by omega) t).const_mul (n:ℝ))
      have e : jet x (n+1) = fun u => (x-u) * jet x n u - n * jet x (n-1) u :=
        funext (jet_succ x n)
      rw [e]
      convert a using 1
      rw [jet_succ x (n+1),Nat.add_sub_cancel,Nat.cast_succ]
      cases n with
      | zero => rw [Nat.cast_zero];ring
      | succ k => rw [Nat.add_sub_cancel];ring

variable {I : Type} [Fintype I]
def scaled (s x : ℝ) (n : ℕ) (t : ℝ) := jet x n (t/s) / s^n

lemma scaled_deriv (s x : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (scaled s x n) (scaled s x (n+1) t) t := by
  have d := ((jet_deriv x n (t/s)).comp t ((hasDerivAt_id' t).div_const s)).div_const (s^n)
  unfold scaled
  convert d using 1
  rw [pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def jetP (s : ℝ) (x : I → ℝ) (a : Idx I) (h : I → ℝ) :=
  ∏ i, scaled s (x i) (a i) (h i)

def axisD (i : I) (f : Fn I) (h : I → ℝ) :=
  deriv (fun t => f (Function.update h i t)) (h i)

def bump (i : I) (a : Idx I) : Idx I := fun j => if j = i then a j + 1 else a j

lemma axisD_jetP (i : I) (s : ℝ) (x : I → ℝ) (a : Idx I) :
    axisD i (jetP s x a) = jetP s x (bump i a) := by
  funext h
  let w := ∏ j ∈ univ.erase i, scaled s (x j) (a j) (h j)
  have e : (fun t => jetP s x a (Function.update h i t)) =
      (fun t => scaled s (x i) (a i) t * w) := by
    funext t
    unfold jetP
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold axisD
  rw [e,((scaled_deriv s (x i) (a i) (h i)).mul_const w).deriv]
  unfold jetP
  rw [← mul_prod_erase _ _ (mem_univ i),show bump i a i = a i + 1 by simp [bump]]
  congr 1
  exact prod_congr rfl fun j hj => by rw [bump,if_neg (mem_erase.mp hj).1]

def along : List I → Fn I → Fn I
  | [], f => f
  | i::l, f => axisD i (along l f)

def counts (l : List I) : Idx I := fun i => l.count i

def ratio (s : ℝ) (x h : I → ℝ) := L (fun i => h i/s) x

theorem mixed (s : ℝ) (x : I → ℝ) (l : List I) :
    along l (ratio s x) = jetP s x (counts l) := by
  induction l with
  | nil =>
    funext h
    simp [along,ratio,L,jetP,scaled,jet,W,counts]
  | cons i l ih =>
    rw [along,ih,axisD_jetP]
    have e : counts (i::l) = bump i (counts l) := by
      funext j
      by_cases h : j=i <;> simp [counts,bump,List.count_cons,h,Ne.symm]
    rw [e]

theorem derivative_at_zero (s : ℝ) (x : I → ℝ) (l : List I) :
    along l (ratio s x) 0 = Wp 1 (counts l) x / s ^ degree (counts l) := by
  rw [mixed]
  simp [jetP,scaled,jet,ell,prod_div_distrib,degree,prod_pow_eq_pow_sum,Wp]

#print axioms jet_deriv
#print axioms axisD_jetP
#print axioms mixed
#print axioms derivative_at_zero
end PriorCheck.Wick