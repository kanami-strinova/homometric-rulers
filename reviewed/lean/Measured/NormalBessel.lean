import WickProduct
import NormalMeasure
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal

variable {I : Type} [Fintype I] {f : Fn I}
set_option maxHeartbeats 800000

omit [Fintype I] in
lemma poly_meas (p : Poly f) : Measurable f := by
  induction p with
  | const => exact measurable_const
  | coord i => exact measurable_pi_apply i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma wick_prod_int (a : Idx I) (hf : Measurable f)
    (hs : Integrable (fun x => (f x)^2) (law I)) :
    Integrable (fun x => Wp 1 a x * f x) (law I) := by
  have w := poly_Wp 1 a
  have q := poly_int (w.pow 2)
  refine (q.add hs).mono' ((poly_meas w).mul hf).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,Pi.add_apply]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (Wp 1 a x - f x),sq_nonneg (Wp 1 a x + f x)]

lemma wick_gram_actual (a b : Idx I) :
    (∫ x, Wp 1 a x * Wp 1 b x ∂law I) = if a=b then fac a else 0 :=
  gram_product (law_moments I) a b

def coeffW (a : Idx I) (f : Fn I) : ℝ := ∫ x, Wp 1 a x * f x ∂law I

lemma coeffW_sub (a b : Idx I) (ba : b ≠ a) (c : ℝ) (hf : Measurable f)
    (hs : Integrable (fun x => (f x)^2) (law I)) :
    coeffW b (fun x => f x - c * Wp 1 a x) = coeffW b f := by
  have h (x : I → ℝ) :
      Wp 1 b x * (f x - c * Wp 1 a x) =
        Wp 1 b x * f x - c * (Wp 1 b x * Wp 1 a x) := by ring
  simp only [coeffW,h]
  rw [integral_sub (wick_prod_int b hf hs)
    ((poly_int ((poly_Wp 1 b).mul (poly_Wp 1 a))).const_mul c),
    integral_const_mul,wick_gram_actual,if_neg ba,mul_zero,sub_zero]

lemma wick_residual (a : Idx I) (hf : Measurable f)
    (hs : Integrable (fun x => (f x)^2) (law I)) :
    let c := coeffW a f / fac a
    let g := fun x => f x - c * Wp 1 a x
    Measurable g ∧ Integrable (fun x => (g x)^2) (law I) ∧
      (∫ x, (g x)^2 ∂law I) = (∫ x, (f x)^2 ∂law I) - (coeffW a f)^2 / fac a := by
  intro c g
  have p := poly_Wp 1 a
  have e : (fun x => (g x)^2) = fun x =>
      (f x)^2 - (2*c) * (Wp 1 a x * f x) + c^2 * (Wp 1 a x * Wp 1 a x) := by
    funext x
    unfold g
    ring
  have t := (wick_prod_int a hf hs).const_mul (2*c)
  have u := (poly_int (p.mul p)).const_mul (c^2)
  refine ⟨hf.sub (measurable_const.mul (poly_meas p)),?_,?_⟩
  · rw [e]
    exact (hs.sub t).add u
  · have v : Integrable (fun x => (f x)^2 - (2*c) * (Wp 1 a x * f x)) (law I) := hs.sub t
    rw [e,integral_add v u,integral_sub hs t,integral_const_mul,integral_const_mul,
      wick_gram_actual,if_pos rfl]
    have pos := (fac_pos a).ne'
    unfold c coeffW
    field_simp
    ring

theorem actual_bessel (S : Finset (Idx I)) (f : Fn I)
    (hf : Measurable f) (hs : Integrable (fun x => (f x)^2) (law I)) :
    (∑ a ∈ S, (∫ x, Wp 1 a x * f x ∂law I)^2 / fac a) ≤ ∫ x, (f x)^2 ∂law I := by
  change (∑ a ∈ S, (coeffW a f)^2 / fac a) ≤ _
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [sum_empty]
    exact integral_nonneg fun _ => sq_nonneg _
  | @insert a S ha ih =>
    let c := coeffW a f / fac a
    let g := fun x => f x - c * Wp 1 a x
    obtain ⟨hm,hi,he⟩ := wick_residual a hf hs
    have u := ih g hm hi
    have eq : (∑ b ∈ S, (coeffW b g)^2 / fac b) = (∑ b ∈ S, (coeffW b f)^2 / fac b) := by
      apply sum_congr rfl
      intro b hb
      rw [show coeffW b g = coeffW b f from
        coeffW_sub a b (ne_of_mem_of_not_mem hb ha) c hf hs]
    rw [eq,he] at u
    rw [sum_insert ha]
    linarith

#print axioms wick_gram_actual
#print axioms actual_bessel
end PriorCheck.Wick