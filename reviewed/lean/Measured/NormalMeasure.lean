import NormalPiece
import NormalMoments
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {J : Finset I} {f g : Fn I}

theorem mon_int (e : I → ℕ) :
    Integrable (monomial e) (law I) ∧ expectation (monomial e) = ∏ i, scalar (e i) :=
  single_prod e normal_integrable normal_moment

lemma expanded_int (p : Expansion J f) : Integrable f (law I) := by
  induction p with
  | term a e _ => exact (mon_int e).1.const_mul a
  | add _ _ u v => exact u.add v

theorem poly_int (p : Poly f) : Integrable f (law I) := by
  classical
  exact expanded_int (expand p)

lemma add_E (a : Integrable f (law I)) (b : Integrable g (law I)) :
    expectation (fun x => f x + g x) = expectation f + expectation g := integral_add a b

lemma scale_E (a : ℝ) (f : Fn I) :
    expectation (fun x => a * f x) = a * expectation f := integral_const_mul a f

lemma indep_power [DecidableEq I] (i : I) (k : ℕ) (p : Expansion (univ.erase i) f) :
    Integrable (fun x => f x * x i ^ k) (law I) ∧
    expectation (fun x => f x * x i ^ k) = expectation f * scalar k := by
  induction p with
  | term a e h =>
    let d : I → ℕ := fun j => e j + axis i k j
    have hd : (fun x => a * monomial e x * x i ^ k) = fun x => a * monomial d x := by
      funext x
      rw [mul_assoc,← at_axis x i k]
      simp only [monomial,d,pow_add,prod_mul_distrib]
    rw [hd,scale_E,scale_E,(mon_int e).2,(mon_int d).2]
    refine ⟨(mon_int d).1.const_mul _,?_⟩
    have eq : (∏ j,scalar (d j)) = (∏ j, scalar (e j))*scalar k := by
      rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ (fun j => scalar (e j)) (mem_univ i)]
      have rest : (∏ j ∈ univ.erase i,scalar (d j)) = ∏ j ∈ univ.erase i,scalar (e j) := by
        apply prod_congr rfl
        intro j hj
        simp [d,axis,(mem_erase.mp hj).1]
      rw [rest]
      simp [d,axis,h i (by simp),scalar,mul_comm]
    rw [eq,mul_assoc]
  | @add u v hu hv ih jh =>
    simp only [add_mul]
    exact ⟨ih.1.add jh.1,by rw [add_E ih.1 jh.1,add_E (expanded_int hu) (expanded_int hv),
      ih.2,jh.2,add_mul]⟩

lemma dominated (p : Piece f) (nn : ∀ x, 0 ≤ f x) (pg : Poly g) (le : ∀ x, f x ≤ g x) :
    Integrable f (law I) := by
  refine (poly_int pg).mono' (piece_measurable p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]
  exact le x

theorem law_moments (I : Type) [Fintype I] : ProductMoments (expectation (I:=I)) where
  const := by intro a; simp [expectation]
  add p q := add_E (poly_int p) (poly_int q)
  scale := fun a f _ => scale_E a f
  ind := by
    classical
    intro c i k p
    exact (indep_power i k (expand_free _ p)).2
  mono p nn pg le := integral_mono (dominated p nn pg le) (poly_int pg) le

theorem actual_bound {b : ℝ} (p : Piece f) (nn : ∀ x, 0 ≤ f x) (h : Upper f b) :
    Integrable f (law I) ∧ (∫ x, f x ∂law I) ≤ b := by
  refine ⟨?_, h.eval (law_moments I) p nn⟩
  obtain ⟨z,hz,d⟩ := h
  exact dominated p nn ((Poly.const b).add (hz.eval (law_moments I)).1) d

#print axioms poly_int
#print axioms law_moments
#print axioms actual_bound
end LinearCode.Gauss.Normal