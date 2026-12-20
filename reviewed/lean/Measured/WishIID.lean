import WishColumns
open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

def oneLaw (A : Mx I) : Measure (I → ℂ) :=
  volume.withDensity (fun x => ENNReal.ofReal (density A x))

lemma density_integrable (hA : A.PosDef) : Integrable (density A) := by
  by_contra h
  exact one_ne_zero ((density_int hA).symm.trans (integral_undef h))

lemma oneLaw_eval (hA : A.PosDef) {s : Set (I → ℂ)} (hs : MeasurableSet s) :
    oneLaw A s = ENNReal.ofReal (∫ x, s.indicator (density A) x) := by
  unfold oneLaw
  rw [withDensity_apply _ hs,integral_indicator hs,
      ofReal_integral_eq_lintegral_ofReal (density_integrable hA).integrableOn
        (Filter.Eventually.of_forall (fun x => (density_pos hA x).le))]

lemma oneLaw_prob (hA : A.PosDef) : IsProbabilityMeasure (oneLaw A) := by
  constructor
  rw [oneLaw_eval hA MeasurableSet.univ,Set.indicator_univ,density_int hA,ENNReal.ofReal_one]

theorem law_iid (J : Type) [Fintype J] (hA : A.PosDef) :
    law J A = Measure.pi (fun _ : J => oneLaw A) := by
  letI := oneLaw_prob hA
  symm
  apply Measure.pi_eq
  intro s hs
  have hms := MeasurableSet.univ_pi hs
  unfold law
  rw [withDensity_apply _ hms,
    ← ofReal_integral_eq_lintegral_ofReal (joint_integrable J hA).integrableOn
      (Filter.Eventually.of_forall (fun Z => (joint_pos hA Z).le)), ← integral_indicator hms]
  have he : (Set.univ.pi s).indicator (joint A) =
      fun Z => ∏ j, (s j).indicator (density A) (Z j) := by
    funext Z
    by_cases hz : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact prod_congr rfl (fun j _ => (Set.indicator_of_mem (hz j (Set.mem_univ j)) _).symm)
    · rw [Set.indicator_of_not_mem hz]
      simp only [Set.mem_pi,Set.mem_univ,forall_true_left] at hz
      push_neg at hz
      obtain ⟨j,hj⟩ := hz
      exact (prod_eq_zero (mem_univ j) (Set.indicator_of_not_mem hj _)).symm
  rw [he, integral_fintype_prod_eq_prod (E:=fun _ => I → ℂ) J
      (fun j => (s j).indicator (density A))]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · exact prod_congr rfl fun j _ => (oneLaw_eval hA (hs j)).symm
  · intro j _
    rw [integral_indicator (hs j)]
    exact integral_nonneg fun x => (density_pos hA x).le

#print axioms law_iid
end PriorCheck.Wish