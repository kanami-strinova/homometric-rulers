import WickBessel
import NormalDensity
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {f : Fn I}
set_option maxHeartbeats 800000

def sqMean (f : Fn I) := ∫ x, (f x)^2 ∂law I

lemma full_series (hm : Measurable f) (hi : Integrable (fun x => (f x)^2) (law I)) :
    Summable (expense 1 f) ∧ ∑' j, expense 1 f j ≤ sqMean f := by
  have nn : 0 ≤ expense 1 f := by
    intro j
    change (0:ℝ) ≤ expense 1 f j
    unfold expense
    positivity
  have fin (U : Finset ℕ) : (∑ j ∈ U, expense 1 f j) ≤ sqMean f := by
    have dis : (↑U : Set ℕ).PairwiseDisjoint (slice I) := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun _ hi hj => ne ((in_slice hi).symm.trans (in_slice hj))
    have b := actual_bessel (U.biUnion (slice I)) f hm hi
    rw [sum_biUnion dis] at b
    simp only [expense_as_sum zero_lt_one]
    exact b
  have u := summable_of_sum_le nn fin
  exact ⟨u,u.tsum_le_of_sum_le fin⟩

lemma tilt_coeff (D : I → ℝ) (a : Idx I) :
    coeffW a (Shift.L D) = mon a D := by
  have h := Shift.shift_integral D (Wp 1 a) (measurable_poly (poly_Wp _ _))
  have eq (x : I → ℝ) : x + D = obs D 1 x := by funext; simp [obs,add_comm]
  simp only [eq,mul_comm (Shift.L D _)] at h
  exact h.symm.trans (inverse_monomial (law_moments I) 1 a D)

lemma tilt_norm (D : I → ℝ) (j : ℕ) :
    expense 1 (Shift.L D) j = (∑ i, D i * D i)^j / j.factorial := by
  have h := Fintype.prod_sum (fun (_ : Fin j) i => D i * D i)
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  rw [h]
  simp only [expense,projection,tilt_coeff,← word_prod,one_pow,mul_one,mul_sum,
    sum_div,prod_mul_distrib]
  refine sum_congr rfl fun w _ => ?_
  have p : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp
  ring

lemma tilt_series (D : I → ℝ) : HasSum (expense 1 (Shift.L D)) (sqMean (Shift.L D)) := by
  have m : sqMean (Shift.L D) = Real.exp (∑ i, D i * D i) := by
    unfold sqMean
    simp only [sq]
    exact Shift.pair D D
  rw [m,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).congr_fun (fun j => tilt_norm D j)

def pert (f : Fn I) (D : I → ℝ) (t : ℝ) : Fn I := fun x => f x + t*Shift.L D x

lemma tilt_prod (D : I → ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) :
    Integrable (fun x => Shift.L D x * f x) (law I) := by
  have m : Integrable (fun x => Shift.L D x * Shift.L D x) (law I) := Shift.pair_integrable D D
  refine (hi.add m).mono' ((Shift.meas D).mul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,Pi.add_apply]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x + Shift.L D x)],
    by nlinarith [sq_nonneg (f x - Shift.L D x)]⟩

lemma pert_sq (D : I → ℝ) (t : ℝ) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) :
    Integrable (fun x => (pert f D t x)^2) (law I) ∧
    sqMean (pert f D t) = sqMean f + 2*t*expectation (fun x => f (x+D)) + t^2*sqMean (Shift.L D) := by
  have m : Integrable (fun x => (Shift.L D x)^2) (law I) := by
    simp only [sq]; exact Shift.pair_integrable D D
  have q := (tilt_prod D hm hi).const_mul (2*t)
  have eq (x : I → ℝ) : (pert f D t x)^2 =
      (f x)^2 + 2*t*(Shift.L D x * f x) + t^2*(Shift.L D x)^2 := by unfold pert; ring
  simp only [eq,sqMean,expectation]
  refine ⟨(hi.add q).add (m.const_mul _),?_⟩
  have b : Integrable (fun x => (f x)^2 + 2*t*(Shift.L D x*f x)) (law I) := hi.add q
  rw [integral_add b (m.const_mul (t^2)),integral_add hi q,integral_const_mul,integral_const_mul]
  rw [show (∫ x, f (x+D) ∂law I) = ∫ x, Shift.L D x * f x ∂law I from Shift.shift_integral D f hm]

#print axioms full_series
#print axioms tilt_series
end PriorCheck.Wick