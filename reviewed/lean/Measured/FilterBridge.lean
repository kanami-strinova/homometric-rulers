import FilterEnergy
import ConcreteSeries
open Filter Finset Classical
namespace PriorCheck.Branch
open Shape

lemma from_epsilon {f : ℕ → ℝ} {a : ℝ} (h : SeriesLimit f a)
    (hn : ∀ k, 0 ≤ f k) : HasSum f a := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨N,hN⟩ := h ε hp
  exact (eventually_ge_atTop N).mono (fun k hk => by rw [Real.dist_eq]; exact hN k hk)

/-- The expansion is originally indexed by input degree k. To charge each
    term to its output degree, retain its own degree assignment, even when
    infinitely many input degrees contribute to one output degree. -/
theorem regroup {R : ℝ} (T : ℕ → Type) [∀ k, Fintype (T k)]
    (degree : ∀ k, T k → ℕ) (w : ∀ k, T k → ℝ) (nn : ∀ k i, 0 ≤ w k i)
    (budget : ∃ L, L ≤ R ∧ SeriesLimit (fun k => ∑ i, w k i) L)
    {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j)
    (err : ∀ j, e j ≤ ∑' k, ∑ i, if degree k i = j then w k i else 0) :
    Summable e ∧ ∑' j, e j ≤ R := by
  obtain ⟨L,hr,hit⟩ := budget
  have hs := from_epsilon hit (fun k => sum_nonneg fun i _ => nn k i)
  let u := fun j k : ℕ => ∑ i, if degree k i = j then w k i else 0
  have hu (j k : ℕ) : 0 ≤ u j k := sum_nonneg fun i _ => by split; exact nn k i; exact le_rfl
  have sm (j : ℕ) : Summable (u j) := Summable.of_nonneg_of_le (hu j)
    (fun k => sum_le_sum fun i _ => by split; exact le_rfl; exact nn k i) hs.summable
  have cap (d : ℕ) : ∑ j ∈ range d, e j ≤ R := by
    refine (sum_le_sum (fun j _ => err j)).trans ?_
    change (∑ j ∈ range d, ∑' k, u j k) ≤ R
    rw [←Summable.tsum_finsetSum (f:=u) (fun j _ => sm j)]
    have g (k : ℕ) : ∑ j ∈ range d, u j k ≤ ∑ i, w k i := by
      unfold u
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite_eq]
      split;exact le_rfl;exact nn k i
    have h := Summable.of_nonneg_of_le (fun k => sum_nonneg fun j _ => hu j k) g hs.summable
    exact (h.tsum_le_tsum g hs.summable).trans (hs.tsum_eq.trans_le hr)
  obtain ⟨z,le,lim⟩ := limit_of_partial e he R cap
  have fin := from_epsilon lim he
  exact ⟨fin.summable,fin.tsum_eq.trans_le le⟩

#print axioms regroup
end PriorCheck.Branch