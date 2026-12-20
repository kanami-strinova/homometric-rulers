import Observation
import RiskSup
open MeasureTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law
variable {I A : Type} [Fintype I] [Fintype A] {n : ℕ}
set_option maxHeartbeats 900000

lemma finite_caps (v : A → Space I) (n : ℕ)
    (bd : ∀ x, Hull v x → ∀ i, 1/2 ≤ 1+x i ∧ 1+x i ≤ 3/2) :
    (fullCaps n v).Nonempty ∧ ∀ c, (experiment n v c).Nonempty := by
  let B := ∑ _i : I, (1:ℝ)
  have le : 0 ≤ B := sum_nonneg fun _ _ => zero_le_one
  have b (x : Space I) (h : Hull v x) : err x 0 ≤ B ∧ err 0 x ≤ B := by
    have a (i : I) : (x i)^2 ≤ 1 := by
      obtain ⟨l,u⟩ := bd x h i
      nlinarith
    have m : ∑ i, (x i)^2 ≤ B := sum_le_sum fun i _ => a i
    simp only [err,Pi.zero_apply,sub_zero,zero_sub,neg_sq]
    exact ⟨m,m⟩
  constructor
  · refine ⟨B,le,fun _ => 0,measurable_const,?_⟩
    intro x h Ω _ μ _ Z _
    exact ⟨integrable_const _,by simpa using (b x h).1⟩
  intro c
  refine ⟨B,le,fun _ => 0,measurable_const,?_⟩
  intro x h
  refine ⟨fun i => Real.sqrt (1+x i),?_,integrable_const _,by simpa using (b x h).2⟩
  intro i
  have p : 0 < 1+x i := lt_of_lt_of_le (by norm_num) (bd x h i).1
  exact ⟨Real.sqrt_pos.mpr p,Real.sq_sqrt p.le⟩

def actualMean (k r n : ℕ) (t : ℝ) : ℝ :=
  (⨅ e : Rule n (Coord k r), worstMean (vertices t) e).toReal

def actualNormal (k r n : ℕ) (t : ℝ) (c : Bool) : ℝ :=
  (⨅ e : Rule n (Coord k r), worstNormal (vertices t) c e).toReal

def actualBench (k r n : ℕ) (t : ℝ) :=
  max (actualNormal k r n t false) (actualNormal k r n t true)

lemma transfer {j k r : ℕ} {t : ℝ} (h : result j n k r t) :
    actualMean k r n t = means k r n t ∧ actualBench k r n t = benchmark k r n t := by
  have f := finite_caps (vertices (k:=k) (r:=r) t) n h.2.2.2.2.2.2.2.2.1
  have g (c : Bool) : actualNormal k r n t c = risk k r n t c := by
    unfold actualNormal risk
    rw [← normal_inf_sup _ c (f.2 c)]
    exact ENNReal.toReal_ofReal (le_csInf (f.2 c) fun _ hb => hb.1)
  refine ⟨?_,by rw [actualBench,benchmark,g,g]⟩
  unfold actualMean means
  rw [← mean_inf_sup _ f.1]
  exact ENNReal.toReal_ofReal (le_csInf f.1 fun _ hb => hb.1)

/-- Paper th:counter, using infima over all measurable rules and suprema
    of the extended nonnegative integrals, including infinite losses. -/
theorem counter (n : ℕ → ℕ) (hn : ∀ j, 0 < n j)
    (h : Tendsto (fun j => (n j:ℝ)/(j:ℝ)^2) atTop (nhds 0)) :
    ∃ (k r : ℕ → ℕ) (t : ℕ → ℝ),
      (∀ᶠ j in atTop, result j (n j) (k j) (r j) (t j) ∧
        r j = ⌊(j:ℝ)/(4*Real.sqrt (n j))⌋₊ ∧
        0 < actualBench (k j) (r j) (n j) (t j) ∧
        factor (r j) ≤ actualMean (k j) (r j) (n j) (t j) /
          actualBench (k j) (r j) (n j) (t j)) ∧
      Tendsto (fun j => factor (r j)) atTop atTop ∧
      Tendsto (fun j => actualMean (k j) (r j) (n j) (t j) /
        actualBench (k j) (r j) (n j) (t j)) atTop atTop := by
  obtain ⟨k,r,t,p,l,_⟩ := small_sample n hn h
  have q := p.mono (fun j hj => show factor (r j) ≤ actualMean (k j) (r j) (n j) (t j) /
      actualBench (k j) (r j) (n j) (t j) from by
    rw [(transfer hj).1,(transfer hj).2]
    exact hj.2.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨k,r,t,?_,l,tendsto_atTop_mono' _ q l⟩
  filter_upwards [p,q] with j hj hj'
  refine ⟨hj,(actual_floor (hn j) hj.2.1).symm,?_,hj'⟩
  rw [(transfer hj).2]
  exact hj.2.2.2.2.2.2.2.2.2.2.1

#print axioms finite_caps
#print axioms transfer
#print axioms counter
end LinearCode.Gauss.Normal