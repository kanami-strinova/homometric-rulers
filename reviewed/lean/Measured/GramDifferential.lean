import GramBase
import Mathlib.Analysis.Calculus.Deriv.Polynomial
open Matrix Filter Finset
open scoped Topology
noncomputable section
namespace PriorCheck.Gram
open Wish
variable {I : Type} [Fintype I] [DecidableEq I]

lemma det_linear (M : Mx I) : HasDerivAt (fun z : ℂ => (1 + z • M).det) M.trace 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det
  have hd := p.hasDerivAt (0 : ℂ)
  unfold p at hd
  rw [Matrix.derivative_det_one_add_X_smul] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro z
  simp [Matrix.eval_det,← Matrix.smul_eq_mul_diagonal]

lemma det_diff (X : Mx I) (z : ℂ) (h : (1 - z • X).det ≠ 0) :
    HasDerivAt (fun t : ℂ => (1 - t • X).det)
      ((1 - z • X).det * -(X * (1 - z • X)⁻¹).trace) z := by
  let A := 1 - z • X
  let M := -(X * A⁻¹)
  have hm : HasDerivAt (fun t : ℂ => (1 + t • M).det) M.trace (z-z) := by
    rw [sub_self]; exact det_linear M
  have hd := (hm.comp (h:=fun t => t - z) z ((hasDerivAt_id' z).sub_const z)).mul_const A.det
  rw [mul_one,mul_comm M.trace] at hd
  have htr : -(X * (1-z • X)⁻¹).trace = M.trace := (trace_neg _).symm
  rw [htr]
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro t
  change (1 - t • X).det = (1 + (t-z) • M).det * A.det
  rw [← det_mul,add_mul,one_mul,Matrix.smul_mul]
  unfold M
  rw [neg_mul,Matrix.mul_assoc,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h),
      mul_one,smul_neg,sub_smul]
  unfold A
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right]

lemma deriv_eq (a : ℕ) (X : Mx I) :
    deriv (kernel a X) =ᶠ[𝓝 0] (fun z => (a:ℂ) * aux a X 0 z) := by
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), (1 - z • X).det ≠ 0 :=
    (anDet _ (anEntry X)).continuousAt.eventually_ne (by simp)
  filter_upwards [hn] with z hz
  unfold kernel aux
  rw [(((det_diff X z hz).inv hz).pow a).deriv]
  simp only [kernel,zero_add,pow_one]
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.succ_sub_one, pow_succ _ a]
    field_simp
    ring

lemma aux_eq (a : ℕ) (X : Mx I) (j : ℕ) :
    aux a X j =ᶠ[𝓝 0] (fun z => (X ^ (j+1)).trace * kernel a X z) +
      (fun z => z * aux a X (j+1) z) := by
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), (1 - z • X).det ≠ 0 :=
    (anDet _ (anEntry X)).continuousAt.eventually_ne (by simp)
  filter_upwards [hn] with z hz
  have hr := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)
  rw [sub_mul,one_mul,Matrix.smul_mul,sub_eq_iff_eq_add] at hr
  have ht := congrArg (fun Y => (X^(j+1) * Y).trace) hr
  simp only [mul_add,mul_one,Matrix.mul_smul,← Matrix.mul_assoc,← pow_succ,
    trace_add,trace_smul,smul_eq_mul] at ht
  simp only [Pi.add_apply,aux,ht,add_mul,mul_assoc]

#print axioms deriv_eq
#print axioms aux_eq
end PriorCheck.Gram