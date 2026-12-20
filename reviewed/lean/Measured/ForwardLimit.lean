import CommonRule
open Finset Filter MeasureTheory
noncomputable section
namespace PriorCheck.Pass
variable {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Ω → J → ℝ}

/-- The majorant and finite risk bounds may depend on the true law. -/
def SeriesInput (μ : Measure Ω) (F : ℕ → Ω → J → ℝ) :=
  ∃ (a b M : ℝ) (u : ℕ → ℕ → ℝ),
    a^2 ≤ (1/2:ℝ)^2 ∧ 0 ≤ M ∧
    (∀ j l, l.factorial*(u j l)^2 ≤ (a^2)^j * (b^2)^l) ∧
    ∀ k i, Integrable (fun x => (F k x i)^2) μ ∧
      Real.sqrt (∫ x, (F k x i)^2 ∂μ) ≤ M * ∑ j ∈ range (k+1), u j (k-j)

omit [Fintype J] in
lemma absolute (m : ∀ k, Measurable (F k)) (e : SeriesInput μ F) :
    ∀ i, ∀ᵐ x ∂μ, Summable (fun k => |F k x i|) := by
  obtain ⟨a,b,M,u,ha,hm,h,hf⟩ := e
  intro i
  exact from_convolution ha hm u h _ (fun k => (measurable_pi_apply i).comp (m k))
    (fun k => (hf k i).1) (fun k => (hf k i).2)

/-- One measurable rule for every law, without choosing a parameter-dependent
exceptional set or requiring the laws to be mutually absolutely continuous.
Only eventual bounds on the finite risks are required. -/
theorem common_rule (m : ∀ k, Measurable (F k)) :
    ∃ T : Ω → J → ℝ, Measurable T ∧
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], SeriesInput ν F →
      (∀ᵐ x ∂ν, ∀ i, Summable (fun k => |F k x i|) ∧
        Tendsto (fun d => partialRule F d x i) atTop (nhds (T x i))) ∧
      ∀ (v : J → ℝ) (B : ℝ),
        (∀ d, Integrable (sqLoss v (partialRule F d)) ν) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, (∫ x, sqLoss v (partialRule F d) x ∂ν) ≤ B+ε) →
        Integrable (sqLoss v T) ν ∧ (∫ x, sqLoss v T x ∂ν) ≤ B := by
  refine ⟨common F,measurable_common m,?_⟩
  intro ν _ h
  have a := ae_all_iff.mpr (absolute m h)
  have cv : ∀ᵐ x ∂ν, ∀ i, Summable (fun k => |F k x i|) ∧
      Tendsto (fun d => partialRule F d x i) atTop (nhds (common F x i)) := by
    filter_upwards [a] with x hx
    intro i
    refine ⟨hx i,?_⟩
    have p := (summable_abs_iff.mp (hx i)).hasSum.tendsto_sum_nat
    unfold common partialRule
    rw [p.liminf_eq]
    exact p
  refine ⟨cv,?_⟩
  intro v B hi bd
  have pass (ε : ℝ) (he : 0 < ε) : Integrable (sqLoss v (common F)) ν ∧
      (∫ x, sqLoss v (common F) x ∂ν) ≤ B+ε := by
    obtain ⟨N,hn⟩ := eventually_atTop.1 (bd ε he)
    apply fatou (l:=fun d => sqLoss v (partialRule F (d+N))) (meas_loss (measurable_common m))
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun d => meas_loss (measurable_partial m (d+N)))
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) _ (fun _ => hi _)
      (fun d => hn _ (Nat.le_add_left _ d))
    filter_upwards [cv] with x hx
    apply tendsto_finset_sum
    intro i _
    exact (((hx i).2.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).pow 2
  refine ⟨(pass 1 (by norm_num)).1,?_⟩
  exact le_of_forall_pos_le_add fun ε he => (pass ε he).2
#print axioms common_rule
end PriorCheck.Pass