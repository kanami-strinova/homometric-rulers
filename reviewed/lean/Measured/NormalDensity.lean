import NormalShift
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace LinearCode.Gauss.Shift

variable {I : Type} [Fintype I]
abbrev γ (I : Type) [Fintype I] := Measure.pi (fun _ : I => gaussianReal 0 1)

lemma translated (D : I → ℝ) :
    (γ I).map (fun x => x + D) = Measure.pi (fun i => gaussianReal (D i) 1) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have e : (fun x : I → ℝ => x + D) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun x => x + D i) ⁻¹' s i) := by
    ext x
    simp
  rw [e,Measure.pi_pi]
  apply prod_congr rfl
  intro i _
  rw [← Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => x + D i)) (hs i),
    gaussianReal_map_add_const,zero_add]

lemma pi_law (D : I → ℝ) :
    Measure.pi (fun i => gaussianReal (D i) 1) =
      (γ I).withDensity (fun x => ENNReal.ofReal (L D x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  let ν := fun i => (gaussianReal 0 1).restrict (s i)
  have ok (i : I) : Integrable (ell (D i)) (ν i) := (ell_integrable _).restrict
  have hp : Integrable (L D) (Measure.pi ν) := prod_integ ν (fun i => ell (D i)) ok
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x => (pos D x).le)]
  unfold L
  rw [prod_int ν (fun i => ell (D i)),ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg fun x => (ell_pos _ _).le)]
  apply prod_congr rfl
  intro i _
  rw [law,withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal (ok i)
    (ae_of_all _ fun x => (ell_pos _ x).le)]

theorem translate_density (D : I → ℝ) :
    (γ I).map (fun x => x + D) =
      (γ I).withDensity (fun x => ENNReal.ofReal (L D x)) :=
  (translated D).trans (pi_law D)

theorem shift_integral (D : I → ℝ) (f : (I → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f (x + D) ∂(γ I)) = ∫ x, L D x * f x ∂(γ I) := by
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : I → ℝ => x+D) (γ I))
    hf.aestronglyMeasurable,translate_density,
    integral_withDensity_eq_integral_toReal_smul (meas D).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (pos D _).le,smul_eq_mul]

theorem shift_integrable (D : I → ℝ) (f : (I → ℝ) → ℝ) (hf : Measurable f) :
    Integrable (fun x => f (x + D)) (γ I) ↔ Integrable (fun x => L D x * f x) (γ I) := by
  change Integrable (f ∘ (fun x => x+D)) _ ↔ _
  rw [← integrable_map_measure hf.aestronglyMeasurable (by fun_prop),translate_density,
    integrable_withDensity_iff_integrable_smul' (meas D).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (pos D _).le,smul_eq_mul]

#print axioms translate_density
#print axioms shift_integral
#print axioms shift_integrable
end LinearCode.Gauss.Shift