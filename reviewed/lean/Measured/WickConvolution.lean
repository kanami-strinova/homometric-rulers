import WickTilt
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {f : Fn I}
set_option maxHeartbeats 800000

def translatedTerm (s : ℝ) (f : Fn I) (h : I → ℝ) (j : ℕ) :=
  ∑ w : Word I j, projection s f j w * ∏ k, h (w k)

lemma pert_coeff (D : I → ℝ) (t : ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) (a : Idx I) :
    coeffW a (pert f D t) = coeffW a f + t * coeffW a (Shift.L D) := by
  have ll : Integrable (fun x => (Shift.L D x)^2) (law I) := by
    simp only [sq]; exact Shift.pair_integrable D D
  have m := wick_prod_int a (Shift.meas D) ll
  have e (x : I → ℝ) : Wp 1 a x * pert f D t x =
      Wp 1 a x * f x + t * (Wp 1 a x * Shift.L D x) := by unfold pert; ring
  simp only [coeffW,e]
  rw [integral_add (wick_prod_int a hm hi) (m.const_mul t),integral_const_mul]

lemma pert_expense (D : I → ℝ) (t : ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) (j : ℕ) :
    expense 1 (pert f D t) j =
      expense 1 f j + 2*t*translatedTerm 1 f D j + t^2*expense 1 (Shift.L D) j := by
  simp only [expense,translatedTerm,projection,pert_coeff D t hm hi,tilt_coeff,← word_prod,
    one_pow,mul_one,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have p : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp
  ring

lemma translate_sum (D : I → ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) :
    HasSum (translatedTerm 1 f D) (expectation (fun x => f (x+D))) := by
  have u (t : ℝ) := full_series (f:=pert f D t)
    (hm.add (measurable_const.mul (Shift.meas D))) (pert_sq D t hm hi).1
  have v := (full_series hm hi).1.hasSum
  have w := tilt_series D
  let p := translatedTerm 1 f D
  have sum : Summable p := by
    refine (((((u 1).1.sub v.summable).sub w.summable).mul_left (1/2)).congr ?_)
    intro j
    rw [pert_expense D 1 hm hi]
    unfold p
    ring
  have le (t : ℝ) :
      (∑' j,expense 1 f j) + 2*t*(∑' j,p j) ≤
      sqMean f + 2*t*expectation (fun x => f (x+D)) := by
    have e : HasSum (expense 1 (pert f D t))
        ((∑' j,expense 1 f j) + 2*t*(∑' j,p j) + t^2*sqMean (Shift.L D)) :=
      ((v.add (sum.hasSum.mul_left (2*t))).add (w.mul_left (t^2))).congr_fun (pert_expense D t hm hi)
    have l := (u t).2
    rw [e.tsum_eq,(pert_sq D t hm hi).2] at l
    exact le_of_add_le_add_right l
  have eq : (∑' j,p j) = expectation (fun x => f (x+D)) := by
    by_contra ne
    let b := (∑' j,p j) - expectation (fun x => f (x+D))
    have nz : b ≠ 0 := sub_ne_zero.mpr ne
    let r := sqMean f - (∑' j,expense 1 f j) + 1
    let t := r/(2*b)
    have e : 2*t*((∑' j,p j) - expectation (fun x => f (x+D))) =
        sqMean f - (∑' j,expense 1 f j) + 1 := by
      change 2*(r/(2*b))*b = r
      field_simp
      ring
    linarith only [le t,e]
  rw [← eq]
  exact sum.hasSum

#print axioms translate_sum
end PriorCheck.Wick