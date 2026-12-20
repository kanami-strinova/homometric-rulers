import NormalMeasure
open MeasureTheory Finset
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law
variable {I A U : Type} [Fintype I] [Fintype A] [Fintype U] [Nonempty U]
variable {n k r : ℕ}

def admissible {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Space I) (x : Space I) :=
  Measurable Z ∧
  (∀ i, Integrable (fun u => Z u i) μ ∧ (∫ u, Z u i ∂μ) = x i) ∧
  ∀ y, Integrable (fun u => (dot (fun i => Z u i - x i) y)^2) μ ∧
    (∫ u, (dot (fun i => Z u i - x i) y)^2 ∂μ) ≤ norm y

abbrev Est (n : ℕ) (I : Type) := Space (Fin n × I) → Space I

def cap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (loss : Ω → ℝ) (b : ℝ) :=
  Integrable loss μ ∧ (∫ u, loss u ∂μ) ≤ b

/-- Uniform finite bounds for all admissible independent samples.
Each law can use its own probability space and measurable representation. -/
def fullCaps (n : ℕ) (v : A → Space I) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ est : Est n I, Measurable est ∧
    ∀ x, Hull v x → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (Z : Ω → Space I), admissible μ Z x →
        cap (Measure.pi (fun _ : Fin n => μ))
          (fun z => err x (est (fun p => Z (z p.1) p.2))) b}

open scoped ENNReal

def flat (U : Type) [Fintype U] [MeasurableSpace U] : Measure U :=
  (Fintype.card U : ℝ≥0∞)⁻¹ • Measure.count

instance flat_prob [MeasurableSpace U] : IsProbabilityMeasure (flat U) := by
  constructor
  have h : (Fintype.card U : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=U)).ne'
  simp [flat,Measure.count_univ,ENat.card_eq_coe_fintype_card,ENNReal.inv_mul_cancel h]

lemma flat_integral [MeasurableSpace U] [MeasurableSingletonClass U] (f : U → ℝ) :
    (∫ u, f u ∂flat U) = (∑ u,f u)/num U := by
  rw [integral_fintype f Integrable.of_finite]
  simp [Measure.real,flat,Measure.smul_apply,smul_eq_mul,← mul_sum,← sum_mul,div_eq_mul_inv,num,mul_comm]

lemma iid_integral [MeasurableSpace U] [MeasurableSingletonClass U] (f : (Fin n → U) → ℝ) :
    (∫ u, f u ∂Measure.pi (fun _ : Fin n => flat U)) = (∑ u,f u)/(num U)^n := by
  rw [integral_fintype f Integrable.of_finite]
  have h (z : Fin n → U) : (Measure.pi fun _ : Fin n => flat U).real {z} = ((num U)^n)⁻¹ := by
    rw [Measure.real,← Set.univ_pi_singleton z,Measure.pi_pi]
    simp [flat,Measure.smul_apply,num]
  simp_rw [h,smul_eq_mul]
  rw [← mul_sum,div_eq_mul_inv,mul_comm]

lemma restrict {v : A → Space I} : fullCaps n v ⊆ meanCaps n v := by
  rintro b ⟨hb,est,_,h⟩
  refine ⟨hb,est,?_⟩
  intro x hx U _ _ Z hm hv
  letI : MeasurableSpace U := ⊤
  haveI : MeasurableSingletonClass U := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have a : admissible (flat U) Z x :=
    ⟨measurable_of_finite Z,fun i => ⟨Integrable.of_finite,(flat_integral _).trans (hm i)⟩,
      fun y => ⟨Integrable.of_finite,(flat_integral _).le.trans (hv y)⟩⟩
  have k := (h x hx U (flat U) Z a).2
  rw [iid_integral] at k
  exact k

abbrev means (k r n : ℕ) (t : ℝ) := sInf (fullCaps n (vertices (k:=k) (r:=r) t))

lemma means_lower {t s : ℝ} (h : Hard k r n t) (g : Comparison k r n t s) :
    (2:ℝ)^r/64 ≤ means k r n t := by
  have ex : (fullCaps n (vertices (k:=k) (r:=r) t)).Nonempty := by
    refine ⟨4*2^r,by positivity,fun _ => 0,measurable_const,?_⟩
    intro x hx Ω _ μ _ Z _
    have p := (g.2 x hx).2.1
    have d : err x 0 = norm x := by simp [err,norm]
    exact ⟨integrable_const _,by simpa [d] using p⟩
  exact (mean_bound h g).trans
    (le_csInf ex fun _ hb => csInf_le (show BddBelow (meanCaps n
      (vertices (k:=k) (r:=r) t)) from ⟨0,fun _ h => h.1⟩) (restrict hb))

#print axioms iid_integral
#print axioms means_lower
end LinearCode.Gauss.Normal