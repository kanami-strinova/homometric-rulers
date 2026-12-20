import RiskIntegral
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law
variable {I A : Type} [Fintype I] [Fintype A] {n : ℕ}
set_option maxHeartbeats 1000000

def worstMean (v : A → Space I) (e : Rule n I) : ℝ≥0∞ :=
  ⨆ x, ⨆ (_ : Hull v x), ⨆ (Ω : Type), ⨆ (_ : MeasurableSpace Ω),
    ⨆ (μ : Measure Ω), ⨆ (_ : IsProbabilityMeasure μ), ⨆ (Z : Ω → Space I),
    ⨆ (_ : admissible μ Z x), ∫⁻ z, ENNReal.ofReal (err x (e.val (fun p => Z (z p.1) p.2)))
      ∂(Measure.pi (fun _ : Fin n => μ))

theorem mean_inf_sup (v : A → Space I) (ne : (fullCaps n v).Nonempty) :
    ENNReal.ofReal (sInf (fullCaps n v)) = ⨅ e : Rule n I, worstMean v e := by
  apply inf_cap _ ne
  intro b
  simp only [worstMean,iSup_le_iff]
  constructor
  · rintro ⟨hb,e,he,p⟩
    refine ⟨hb,⟨e,he⟩,?_⟩
    intro x hx Ω _ μ _ Z a
    have m : Measurable (fun z : Fin n → Ω => e (fun j => Z (z j.1) j.2)) :=
      he.comp (measurable_pi_lambda _ fun j =>
        (measurable_pi_apply j.2).comp (a.1.comp (measurable_pi_apply j.1)))
    exact (cap_iff_lintegral _ _ (loss_meas x _ m)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hb).mp (p x hx Ω μ Z a)
  · rintro ⟨hb,⟨e,he⟩,p⟩
    refine ⟨hb,e,he,?_⟩
    intro x hx Ω mΩ μ prob Z a
    have m : Measurable (fun z : Fin n → Ω => e (fun j => Z (z j.1) j.2)) :=
      he.comp (measurable_pi_lambda _ fun j =>
        (measurable_pi_apply j.2).comp (a.1.comp (measurable_pi_apply j.1)))
    exact (cap_iff_lintegral _ _ (loss_meas x _ m)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hb).mpr (p x hx Ω mΩ μ prob Z a)

def worstNormal (v : A → Space I) (c : Bool) (e : Rule n I) : ℝ≥0∞ :=
  ⨆ x, ⨆ (_ : Hull v x), ∫⁻ g, ENNReal.ofReal
    (err (e.val (raw c x (fun i => Real.sqrt (1+x i)) g)) x) ∂law (Fin n × I)

lemma gaussian_loss_meas (c : Bool) (x σ : Space I) (e : Est n I) (he : Measurable e) :
    Measurable (fun g => err (e (raw c x σ g)) x) := by
  have m : Measurable (raw (n:=n) c x σ) := by
    refine measurable_pi_lambda _ fun i => ?_
    cases c
    · exact measurable_const.add (measurable_pi_apply i)
    · exact measurable_const.mul (measurable_pi_apply i)
  have mm := he.comp m
  unfold err
  exact Finset.measurable_sum _ (fun i _ =>
    (((measurable_pi_apply i).comp mm).sub measurable_const).pow_const _)

theorem normal_inf_sup (v : A → Space I) (c : Bool) (ne : (experiment n v c).Nonempty) :
    ENNReal.ofReal (sInf (experiment n v c)) = ⨅ e : Rule n I, worstNormal v c e := by
  apply inf_cap _ ne
  intro b
  simp only [worstNormal,iSup_le_iff]
  constructor
  · rintro ⟨hb,e,he,p⟩
    refine ⟨hb,⟨e,he⟩,?_⟩
    intro x hx
    obtain ⟨σ,hσ,cap'⟩ := p x hx
    have eq : (fun i => Real.sqrt (1+x i)) = σ := by
      funext i
      rw [← (hσ i).2,Real.sqrt_sq (hσ i).1.le]
    rw [eq]
    exact (cap_iff_lintegral _ _ (gaussian_loss_meas c x σ e he)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hb).mp cap'
  · rintro ⟨hb,⟨e,he⟩,p⟩
    refine ⟨hb,e,he,?_⟩
    intro x hx
    obtain ⟨_,_,_,_,pre⟩ := ne
    obtain ⟨σ,hσ,_⟩ := pre x hx
    refine ⟨σ,hσ,?_⟩
    have eq : (fun i => Real.sqrt (1+x i)) = σ := by
      funext i
      rw [← (hσ i).2,Real.sqrt_sq (hσ i).1.le]
    have le := p x hx
    rw [eq] at le
    exact (cap_iff_lintegral _ _ (gaussian_loss_meas c x σ e he)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hb).mpr le

#print axioms mean_inf_sup
#print axioms normal_inf_sup
end LinearCode.Gauss.Normal
