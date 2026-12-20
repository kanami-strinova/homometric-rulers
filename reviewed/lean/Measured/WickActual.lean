import WickFinal
import NormalMeasure
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J : Type} {f : Fn I}

lemma measurable_poly (p : Poly f) : Measurable f := by
  induction p with
  | const => exact measurable_const
  | coord i => exact measurable_pi_apply i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

variable [Fintype I] [Fintype J]
lemma bias_variance (p : Poly f) {a : ℝ} (m : expectation f = a) (v : ℝ) :
    expectation (fun x => (f x-v)^2) =
      (a-v)^2 + expectation (fun x => (f x-a)^2) := by
  have eq (x : I → ℝ) : (f x-v)^2 =
      (a-v)^2 + ((2*(a-v))*(f x-a) + (f x-a)^2) := by ring
  have b := sub_poly p (.const a)
  have u := (Poly.const (2*(a-v))).mul b
  have c := law_moments I
  have z : expectation (fun x => f x - a) = 0 := by
    have e : (fun x => f x - a) = fun x => (-a) + f x := by funext; ring
    rw [e,c.add (.const _) p,c.const,m,neg_add_cancel]
  simp only [eq]
  rw [c.add (.const _) (u.add (b.pow 2)),c.const,c.add u (b.pow 2),c.scale _ b,z,
    mul_zero,zero_add]

/-- The same measurable polynomial estimator works at every centre and
    against every target. All first and squared-loss integrals below are
    with respect to the product of standard Gaussian measures. -/
theorem gaussian_inverse {s : ℝ} (hs : 0 < s) (Q : (I → ℝ) → J → ℝ)
    (q : ∀ i, Poly (fun y => Q y i)) :
    ∃ T : (I → ℝ) → J → ℝ, Measurable T ∧ (∀ i, Poly (fun x => T x i)) ∧
      ∀ y, (∀ i, Integrable (fun x => T (obs y s x) i) (law I) ∧
        (∫ x, T (obs y s x) i ∂law I) = Q y i) ∧
        ∃ (D : J → Finset ℕ) (A : J → Tensors I),
          (∀ i, Taylor (fun z => Q z i) y (D i) (A i)) ∧
          ∀ v : J → ℝ, Integrable (fun x => ∑ i, (T (obs y s x) i-v i)^2) (law I) ∧
            (∫ x, ∑ i, (T (obs y s x) i-v i)^2 ∂law I) =
              (∑ i, (Q y i-v i)^2) + ∑ i, cost (D i) (A i) s := by
  choose T pol est var using (fun i => scalar_inverse hs (q i))
  refine ⟨fun x i => T i x,measurable_pi_lambda _ (fun i => measurable_poly (pol i)),pol,?_⟩
  intro y
  have e := law_moments I
  have m (i : J) := est i expectation e y
  have p (i : J) := poly_obs (pol i) y s
  refine ⟨fun i => ⟨poly_int (p i),m i⟩,?_⟩
  choose D A t w using (fun i => var i y)
  refine ⟨D,A,t,fun v => ?_⟩
  have a (i : J) := (sub_poly (p i) (.const (v i))).pow 2
  let F := fun (i : J) x => (T i (obs y s x) - v i)^2
  refine ⟨poly_int (poly_sum univ F a),?_⟩
  apply Eq.trans (sum_E e univ F a)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (bias_variance (p i) (m i) (v i)).trans
    (congrArg ((Q y i - v i)^2 + ·) (w i expectation e))

#print axioms gaussian_inverse
end PriorCheck.Wick