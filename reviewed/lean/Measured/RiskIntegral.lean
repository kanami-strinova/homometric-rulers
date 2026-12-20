import GaussianCaps

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace LinearCode.Gauss.Normal
variable {I A : Type} [Fintype I] [Fintype A]
set_option maxHeartbeats 1000000

theorem cap_iff_lintegral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (m : Measurable f) (nn : ∀ x, 0 ≤ f x) {b : ℝ} (hb : 0 ≤ b) :
    cap μ f b ↔ (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b := by
  have h : 0 ≤ᵐ[μ] f := ae_of_all _ nn
  constructor
  · rintro ⟨hi,le⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi h]
    exact ENNReal.ofReal_le_ofReal le
  · intro le
    have hi : Integrable f μ :=
      ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr
        (lt_of_le_of_lt le ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi h] at le
    exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb).mp le⟩

theorem inf_cap {T : Type} {U : Set ℝ} (r : T → ℝ≥0∞) (ne : U.Nonempty)
    (defn : ∀ b, b ∈ U ↔ 0 ≤ b ∧ ∃ e, r e ≤ ENNReal.ofReal b) :
    ENNReal.ofReal (sInf U) = ⨅ e, r e := by
  have bd : BddBelow U := ⟨0,fun b hb => ((defn b).mp hb).1⟩
  apply le_antisymm
  · refine le_iInf fun e => ?_
    by_cases ht : r e = ∞
    · rw [ht]; exact le_top
    have k : (r e).toReal ∈ U := (defn _).mpr ⟨ENNReal.toReal_nonneg,e,
      (ENNReal.ofReal_toReal ht).symm.le⟩
    exact (ENNReal.ofReal_le_ofReal (csInf_le bd k)).trans ENNReal.ofReal_toReal_le
  · have le (b : ℝ) (u : b ∈ U) : (⨅ e, r e) ≤ ENNReal.ofReal b := by
      obtain ⟨_,e,h⟩ := (defn b).mp u
      exact iInf_le_of_le e h
    obtain ⟨a,ha⟩ := ne
    have ht : (⨅ e, r e) ≠ ∞ := (lt_of_le_of_lt (le a ha) ENNReal.ofReal_lt_top).ne
    have hl : (⨅ e, r e).toReal ≤ sInf U := by
      refine le_csInf ⟨a,ha⟩ fun b hb => ?_
      apply (ENNReal.ofReal_le_ofReal_iff ((defn b).mp hb).1).mp
      rw [ENNReal.ofReal_toReal ht]
      exact le b hb
    exact (ENNReal.ofReal_toReal ht).symm.le.trans (ENNReal.ofReal_le_ofReal hl)

abbrev Rule (n : ℕ) (I : Type) [Fintype I] := {e : Est n I // Measurable e}

lemma loss_meas {Ω : Type} [MeasurableSpace Ω] (x : Space I) (f : Ω → Space I)
    (h : Measurable f) : Measurable (fun u => err x (f u)) := by
  unfold err
  fun_prop

#print axioms cap_iff_lintegral
#print axioms inf_cap
end LinearCode.Gauss.Normal