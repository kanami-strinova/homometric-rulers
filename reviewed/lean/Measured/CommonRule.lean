import FatouRisk
open Finset Filter MeasureTheory
noncomputable section
namespace PriorCheck.Pass
variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a b M : ℝ} {F : ℕ → Ω → J → ℝ}

lemma from_convolution [IsProbabilityMeasure μ]
    (ha : a^2 ≤ (1/2:ℝ)^2) (hm : 0 ≤ M)
    (u : ℕ → ℕ → ℝ) (input : ∀ j l, l.factorial*(u j l)^2 ≤ (a^2)^j * (b^2)^l)
    (f : ℕ → Ω → ℝ) (m : ∀ k, Measurable (f k))
    (hi : ∀ k, Integrable (fun x => f k x ^ 2) μ)
    (bd : ∀ k, Real.sqrt (∫ x, f k x ^ 2 ∂μ) ≤ M * ∑ j ∈ range (k+1), u j (k-j)) :
    ∀ᵐ x ∂μ, Summable (fun k => |f k x|) := by
  have l1 (k : ℕ) := square_l1 (m k) (hi k)
  apply abs_sum m (fun k => (l1 k).1)
  let g := fun k => ∫ x, |f k x| ∂μ
  have bound (k : ℕ) : |g k| ≤ M * ∑ j ∈ range (k+1), u j (k-j) := by
    refine le_trans ?_ (bd k)
    exact (Real.le_sqrt (abs_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))).mpr
      (by rw [sq_abs];exact (l1 k).2)
  obtain ⟨v,hv⟩ := Shape.convolution ha hm u input g bound
  apply summable_abs_iff.mp
  apply HasSum.summable (a:=v)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg _)]
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨N,h⟩ := hv ε hp
  exact (eventually_ge_atTop N).mono (fun k hk => by rw [Real.dist_eq]; exact h k hk)

def partialRule (F : ℕ → Ω → J → ℝ) (d : ℕ) (x : Ω) (i : J) :=
  ∑ k ∈ range d, F k x i

/-- All parameter values use the same measurable function. The law is
absent from its definition, including the definition on exceptional sets. -/
def common (F : ℕ → Ω → J → ℝ) (x : Ω) (i : J) :=
  liminf (fun d => partialRule F d x i) atTop

lemma measurable_partial (m : ∀ k, Measurable (F k)) (d : ℕ) :
    Measurable (partialRule F d) :=
  measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply i).comp (m k)

lemma measurable_common (m : ∀ k, Measurable (F k)) : Measurable (common F) :=
  measurable_pi_lambda _ fun i => Measurable.liminf
    (fun d => (measurable_pi_apply i).comp (measurable_partial m d))

variable [Fintype J]
def sqLoss (v : J → ℝ) (f : Ω → J → ℝ) (x : Ω) := ∑ i, (f x i-v i)^2

lemma meas_loss {v : J → ℝ} {f : Ω → J → ℝ} (m : Measurable f) :
    Measurable (sqLoss v f) :=
  Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp m).sub measurable_const).pow_const 2

lemma risk_lim (m : ∀ k, Measurable (F k))
    (ae : ∀ i, ∀ᵐ x ∂μ, Summable (fun k => |F k x i|))
    (v : J → ℝ) (B : ℝ)
    (hi : ∀ d, Integrable (sqLoss v (partialRule F d)) μ)
    (hc : ∀ d, (∫ x, sqLoss v (partialRule F d) x ∂μ) ≤ B) :
    Integrable (sqLoss v (common F)) μ ∧
      (∫ x, sqLoss v (common F) x ∂μ) ≤ B := by
  apply fatou (meas_loss (measurable_common m)) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun d => meas_loss (measurable_partial m d))
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) _ hi hc
  filter_upwards [ae_all_iff.mpr ae] with x hx
  apply tendsto_finset_sum
  intro i _
  have h := (summable_abs_iff.mp (hx i)).hasSum.tendsto_sum_nat
  have p : Tendsto (fun d => partialRule F d x i) atTop (nhds (common F x i)) := by
    unfold common partialRule
    rw [h.liminf_eq]
    exact h
  exact (p.sub tendsto_const_nhds).pow 2

#print axioms from_convolution
#print axioms measurable_common
#print axioms risk_lim
end PriorCheck.Pass