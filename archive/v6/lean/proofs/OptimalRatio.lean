import Minimizer
import Reduction

open Finset DirectPair Joint.Runs
noncomputable section
namespace Lower
variable {d M p n : ℕ} {A B : Finset ℤ} {Q δ C K : ℝ} {J R : Finset ℕ}

/-- A single pair of designs and the same achieved optimal values work at
both signs of the first correlation. The denominator is positive. -/
def Witness (d : ℕ) (Q δ X L : ℝ) : Prop :=
  ∃ (A B : Finset ℤ) (u v : ℕ → ℝ),
    Valid A B d Q ∧ Attained A d δ u ∧ Attained B d δ v ∧
    Attained A d (2-δ) u ∧ Attained B d (2-δ) v ∧
    0 < total d v ∧ X^3 ≤ L * (total d u / total d v)

theorem attained (hn : 0 ≤ δ) (hu : δ ≤ 1) (hd : 0 < d) (ok : Complete A d) :
    ∃ u : ℕ → ℝ, Attained A d δ u ∧ Attained A d (2-δ) u ∧ 0 < total d u := by
  have a (i : ℕ) : ∃ v : ℝ, i < d → Optimal A δ i v := by
    by_cases hi : i < d
    · obtain ⟨v,hv⟩ := optimal_exists (S:=A) (h:=i) hn hu (by rw [bin_card]; exact ok i hi)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun t => (hi t).elim⟩
  obtain ⟨u,p⟩ := Classical.axiomOfChoice a
  refine ⟨u,p,fun i hi => (Filters.sign_iff ..).mpr (p i hi),?_⟩
  unfold total
  have e (i : ℕ) (hi : i ∈ range d) : 0 < omegaW d i * u i :=
    mul_pos (w_bounds (mem_range.mp hi)).1 (optimal_pos hn hu (p i (mem_range.mp hi)))
  exact lt_of_lt_of_le (e 0 (mem_range.mpr hd))
    (single_le_sum (fun i hi => (e i hi).le) (mem_range.mpr hd))

theorem finite_ratio (T : Layout A B d M p n Q C K J R) (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hd : δ*(M:ℝ)^2 ≤ 1) :
    Witness d Q δ M (Dconst C*K) := by
  obtain ⟨u,au,au',_⟩ := attained hn hu T.dim T.valid.completeA
  obtain ⟨v,av,av',pv⟩ := attained hn hu T.dim T.valid.completeB
  refine ⟨A,B,u,v,T.valid,au,av,au',av',pv,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ pv]
  exact T.cubic hn hu hd au av

theorem control (T : Valid A B d Q) (hn : 0 ≤ δ) (hu : δ ≤ 1) (hd : 0 < d)
    {X L : ℝ} (small : X^3 ≤ L) : Witness d Q δ X L := by
  obtain ⟨u,au,au',pu⟩ := attained hn hu hd T.completeA
  have eq : Valid A A d Q := ⟨T.endA,T.endA,T.completeA,T.completeA,fun _ => rfl,
    rfl,T.sizeA,T.sizeA,T.capA,T.capA⟩
  exact ⟨A,A,u,u,eq,au,au,au',au',pu,by rw [div_self pu.ne',mul_one];exact small⟩

#print axioms attained
#print axioms finite_ratio
#print axioms control
end Lower

