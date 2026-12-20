import NormalDensity
noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace LinearCode.Gauss.Shift

variable {I : Type} [Fintype I]
def overlap (D x : I → ℝ) := min 1 (L D x) / 2

lemma overlap_pos (D x : I → ℝ) : 0 < overlap D x :=
  div_pos (lt_min zero_lt_one (pos D x)) (by norm_num)

lemma overlap_integrable (D : I → ℝ) : Integrable (overlap D) (γ I) := by
  have h : Integrable (L D) (γ I) :=
    prod_integ _ (fun i => ell (D i)) (fun i => ell_integrable (D i))
  exact ((integrable_const (1 : ℝ)).inf h).div_const 2

lemma overlap_mean_pos (D : I → ℝ) : 0 < ∫ x, overlap D x ∂(γ I) := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (overlap_pos D x).le)
    (overlap_integrable D)]
  have e : Function.support (overlap D) = Set.univ :=
    Set.eq_univ_of_forall (fun x => (overlap_pos D x).ne')
  rw [e,measure_univ]
  exact zero_lt_one

lemma overlap_le (D x : I → ℝ) (z : ℝ) :
    overlap D x ≤ z^2 + L D x * (z-1)^2 := by
  have low : (1:ℝ)/2 ≤ z^2 + (z-1)^2 := by nlinarith [sq_nonneg (z-1/2)]
  have h : 0 ≤ min 1 (L D x) := le_min zero_le_one (pos D x).le
  calc
    overlap D x = min 1 (L D x) * (1/2) := by unfold overlap;ring
    _ ≤ min 1 (L D x) * (z^2 + (z-1)^2) := mul_le_mul_of_nonneg_left low h
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

theorem two_point (D : I → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (I → ℝ) → ℝ, Measurable f →
      Integrable (fun x => (f x)^2) (γ I) →
      Integrable (fun x => (f (x+D)-1)^2) (γ I) →
      c ≤ (∫ x, (f x)^2 ∂(γ I)) + ∫ x, (f (x+D)-1)^2 ∂(γ I) := by
  refine ⟨_,overlap_mean_pos D,?_⟩
  intro f hf h0 h1
  let g := fun x => (f x - 1)^2
  have hg : Measurable g := by unfold g; fun_prop
  have h2 := (shift_integrable D g hg).mp h1
  change _ ≤ _ + ∫ x, g (x+D) ∂(γ I)
  rw [shift_integral D g hg,← integral_add h0 h2]
  exact integral_mono (overlap_integrable D) (h0.add h2) (fun x => overlap_le D x (f x))

#print axioms overlap_mean_pos
#print axioms two_point
end LinearCode.Gauss.Shift