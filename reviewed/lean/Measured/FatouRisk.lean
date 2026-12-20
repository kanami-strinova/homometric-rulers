import NormalMeasure
import ShapeSeries
open Finset Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace PriorCheck.Pass
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite cap on the losses survives an almost sure limit. -/
lemma fatou {l : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ}
    (mf : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (ml : ∀ n, Measurable (l n)) (pos : ∀ n x, 0 ≤ l n x)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => l n x) atTop (nhds (f x)))
    (hi : ∀ n, Integrable (l n) μ) (hb : ∀ n, (∫ x, l n x ∂μ) ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  let u := fun n x => ENNReal.ofReal (l n x)
  have bd (n : ℕ) : (∫⁻ x, u n x ∂μ) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (pos n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := by
    apply le_trans _ (le_trans (lintegral_liminf_le (μ:=μ) (f:=u) (fun n => (ml n).ennreal_ofReal))
      (liminf_le_of_le (h:=fun b h => let ⟨n,hn⟩ := h.exists; hn.trans (bd n))))
    apply lintegral_mono_ae
    filter_upwards [lim] with x hx
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).symm.le
  have hf : Integrable f μ :=
    ⟨mf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall nn)).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall nn)] at h
  exact ⟨hf,(ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (pos 0)).trans (hb 0))).mp h⟩

lemma abs_sum {u : ℕ → Ω → ℝ} (m : ∀ k, Measurable (u k))
    (hi : ∀ k, Integrable (fun x => |u k x|) μ)
    (s : Summable (fun k => ∫ x, |u k x| ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun k => |u k x|) := by
  let f := fun k x => ENNReal.ofReal |u k x|
  have h : (∫⁻ x, ∑' k, f k x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (f:=f) (fun k => (m k).abs.ennreal_ofReal.aemeasurable)]
    have eq (k : ℕ) : (∫⁻ x, f k x ∂μ) = ENNReal.ofReal (∫ x, |u k x| ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall fun _ => abs_nonneg _)).symm
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun x => abs_nonneg _) s]
    exact ENNReal.ofReal_ne_top
  have hm : Measurable (fun x => ∑' k, f k x) :=
    Measurable.ennreal_tsum (fun k => (m k).abs.ennreal_ofReal)
  filter_upwards [ae_lt_top hm h] with x hx
  simpa only [f,ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hx.ne

lemma square_l1 [IsProbabilityMeasure μ] {f : Ω → ℝ} (m : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) :
    Integrable (fun x => |f x|) μ ∧ (∫ x, |f x| ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  have a := ((memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr hi).integrable
    (show (1:ℝ≥0∞) ≤ 2 by norm_num)
  have hi' : Integrable (fun x => |f x|) μ := a.abs
  let t := ∫ x, |f x| ∂μ
  have b := hi'.const_mul (2*t)
  have e : (∫ x, 2*t*|f x| ∂μ) ≤ (∫ x, f x^2 + t^2 ∂μ) := by
    apply integral_mono b (hi.add (integrable_const _))
    intro x
    change 2*t*|f x| ≤ f x^2 + t^2
    nlinarith [sq_nonneg (|f x|-t),sq_abs (f x)]
  rw [integral_add hi (integrable_const _),integral_const_mul] at e
  simp [integral_const, Measure.real] at e
  exact ⟨hi',by unfold t at e; nlinarith⟩

#print axioms fatou
#print axioms abs_sum
#print axioms square_l1
end PriorCheck.Pass