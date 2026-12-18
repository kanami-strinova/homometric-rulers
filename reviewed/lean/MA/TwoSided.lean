import EnergySplit
import EndToEnd
open Finset DirectPair Joint Joint.Runs Lower
noncomputable section
namespace SectionsMA
variable {d : ℕ} {δ Q : ℝ} {A B : Finset ℤ} {u v : ℕ → ℝ}

theorem attained_of_info (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (span : Span A ((d:ℤ)-1)) (ai : Information A d δ u) : Attained A d δ u := by
  obtain ⟨K,Z,inv,iz,z⟩ := ai
  let P := Gaussian.score A K
  have hs : ∀ x ∈ A, 0 ≤ x ∧ x < d := by
    intro x hx
    have := span.2.2 x hx
    omega
  have sc : Fisher.Scores A δ d P := fun j _ => Gaussian.score_eq inv j
  have fi : Fisher.Inverse A P d Z := by
    intro i hi j hj
    simpa only [Fisher.info,P,Gaussian.trace_eq inv] using iz i hi j hj
  intro i hi
  rw [z i hi]
  exact Fisher.optimal hn hu hs sc fi hi

def Cmax : ℝ := (24576*(8*(1728*48+198)))^5 * 32^3

/-- No decomposition, variational or energy hypotheses. -/
theorem all_pairs (hd : 8 ≤ d) (q : 1 ≤ Q) (qd : Q ≤ d) (hn : 0 ≤ δ) (hx : δ ≤ 1)
    (ok : Valid A B d Q) (ai : Information A d δ u) (bi : Information B d δ v) :
    (total d u / total d v)^5 ≤ Cmax * Q^3 := by
  let U := layout B
  have hd0 : 0 < d := by omega
  rw [total_loss d u hd0,total_loss d v hd0,mul_div_mul_left _ _ (by positivity : (d:ℝ)^2 ≠ 0)]
  have au := attained_of_info hn hx ok.endA ai
  have av := attained_of_info hn hx ok.endB bi
  have pu : ∀ i < d, 0 < u i := fun i hi => optimal_pos hn hx (au i hi)
  have pv : ∀ i < d, 0 < v i := fun i hi => optimal_pos hn hx (av i hi)
  have hom (i : ℕ) : U.count i = ((starts A i).card:ℝ) := by
    rw [ok.equal]; exact count_eq ok.endB i
  have sub (i : ℕ) (hi : i ∈ Pos d) : i < d := mem_range.mp (mem_erase.mp hi).2
  have cnt (i : ℕ) (hi : i ∈ Pos d) : 1 ≤ U.count i ∧ U.count i ≤ d := by
    rw [hom i]
    constructor
    · exact_mod_cast ok.completeA i (sub i hi)
    · exact_mod_cast (card_filter_le A (fun x => x+(i:ℤ) ∈ A)).trans ok.sizeA
  have budget : ∑ i ∈ Pos d, U.count i ≤ Q*d := by
    rw [sum_congr rfl (fun i _ => hom i)]
    exact (pairSum A d).trans ok.capA
  have ub (i : ℕ) (hi : i < d) : u i ≤ 8/((starts A i).card:ℝ) := by
    rw [←bin_card]
    have m : 0 < (bin A i).card := by rw [bin_card]; exact ok.completeA i hi
    exact (le_div_iff₀ (by exact_mod_cast m : (0:ℝ) < (bin A i).card)).mpr
      (trivial_bound A hn hx (au i hi) m)

  have z : u 0 ≤ 8 := (ub 0 hd0).trans
    (div_le_self (by norm_num) (by exact_mod_cast ok.completeA 0 hd0))
  have num : loss d u ≤ 8*(1/(d:ℝ) + ∑ i ∈ Pos d, wt d i / U.count i) := by
    unfold loss
    rw [mul_add,mul_sum]
    apply add_le_add
    · rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right z (by positivity)
    · apply sum_le_sum
      intro i hi
      rw [hom,← mul_div_assoc,mul_comm (8:ℝ),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ub i (sub i hi)) (wtFacts hd i hi).2.1
  refine U.finite_ma hd q qd hn hx cnt budget (fun i hi => pv i (sub i hi)) ?_
    (loss_lower hd pu).2.le (loss_lower hd pv).2 num (loss_lower hd pv).1
  intro h hh
  obtain ⟨W,hw,r⟩ := (av h (sub h hh)).1
  refine ⟨pieces (symmW W),?_,?_⟩
  · rw [U.variance2_eq_maVariance,cost_eq ok.endB,r]
  · intro i hi
    have ip : 0 < i := Nat.pos_of_ne_zero (mem_erase.mp hi).1
    rw [lag_weight ok.endB W ip,hw i]
    split <;> norm_num

theorem sharp_zero :
    ∃ Q₀ C c : ℝ, 1 ≤ Q₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (d : ℕ) (Q : ℝ), Q₀ ≤ Q → Q ≤ d →
      (∀ A B u v, FisherPair d Q 0 A B u v →
          (total d u / total d v)^5 ≤ C * Q^3) ∧
      (∃ A B u v, FisherPair d Q 0 A B u v ∧
          Q^3 ≤ c * (total d u / total d v)^5) := by
  obtain ⟨q,c,hq,hc,lo⟩ := Lower.three_fifths
  refine ⟨max q 8,Cmax,c,hq.trans (le_max_left ..),by unfold Cmax; positivity,hc,?_⟩
  intro d Q h hd
  have h8 : 8 ≤ Q := (le_max_right ..).trans h
  refine ⟨?_,lo d Q ((le_max_left ..).trans h) hd⟩
  intro A B u v ok
  exact all_pairs (by exact_mod_cast h8.trans hd) (by linarith) hd le_rfl zero_le_one
    ok.1 ok.2.1 ok.2.2.1

#print axioms attained_of_info
#print axioms all_pairs
#print axioms sharp_zero
end SectionsMA
