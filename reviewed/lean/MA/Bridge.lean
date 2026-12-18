import Equal
import Covariance
open Finset Rectangle
noncomputable section
namespace Joint.Runs

lemma corr_eq_cov (δ : ℝ) (x y : ℤ) : corr δ (x-y) = maCov δ x y := by
  by_cases h : x=y
  · simp [corr,maCov,h]
  · simp [maCov,corr,h,sub_ne_zero.mpr h]
    split <;> ring

/-- F/d², with a free variance coordinate at index zero. -/
def loss (d : ℕ) (v : ℕ → ℝ) :=
  v 0 / d + ∑ i ∈ Pos d, wt d i * v i

lemma loss_lower {d : ℕ} (hd : 8 ≤ d) {v : ℕ → ℝ}
    (pv : ∀ i < d, 0 < v i) :
    (∑ i ∈ Pos d, wt d i * v i) ≤ loss d v ∧ 0 < loss d v := by
  have a : 0 < v 0 / d := div_pos (pv 0 (by omega)) (by exact_mod_cast (show 0 < d by omega))
  have b : 0 ≤ ∑ i ∈ Pos d, wt d i * v i := sum_nonneg fun i hi =>
      mul_nonneg (wtFacts hd i hi).2.1 (pv i (mem_range.mp (mem_erase.mp hi).2)).le
  unfold loss
  exact ⟨le_add_of_nonneg_left a.le,add_pos_of_pos_of_nonneg a b⟩

variable {ι : Type} (U : Runs ι)

/-- A sufficient model interface for the upper bound. The numerator need
only beat equal weighting. The denominator needs the positive-diagonal
equations and the ordinary MA covariance cost, with no prior lower bound. -/
theorem homometric_ma {d : ℕ} {Q δ : ℝ} (A : Finset ℤ) (u v : ℕ → ℝ)
    (hd : 8 ≤ d) (q : 1 ≤ Q) (qd : Q ≤ d) (hn : 0 ≤ δ) (hx : δ ≤ 1)
    (size : A.card ≤ d) (cap : (A.card:ℝ)^2 ≤ Q*d)
    (complete : ∀ i < d, 1 ≤ (starts A i).card)
    (hom : ∀ i < d, U.count i = ((starts A i).card:ℝ))
    (pu : ∀ i < d, 0 < u i) (pv : ∀ i < d, 0 < v i)
    (upper : ∀ i < d, u i ≤ uniformRisk A δ i)
    (obs : ∀ h ∈ Pos d, ∃ P : ι → Kernel, U.maVariance P δ ≤ v h ∧
      ∀ i ∈ Pos d, U.lag P i = if i=h then 1/2 else 0) :
    (loss d u / loss d v)^5 ≤ (24576*(8*(1728*48+198)))^5 * 32^3 * Q^3 := by
  have sub (i : ℕ) (hi : i ∈ Pos d) : i < d := mem_range.mp (mem_erase.mp hi).2
  have cnt (i : ℕ) (hi : i ∈ Pos d) : 1 ≤ U.count i ∧ U.count i ≤ d := by
    rw [hom i (sub i hi)]
    constructor
    · exact_mod_cast complete i (sub i hi)
    · exact_mod_cast (card_filter_le A (fun x => x+(i:ℤ) ∈ A)).trans size
  have budget : ∑ i ∈ Pos d, U.count i ≤ Q*d := by
    rw [sum_congr rfl (fun i hi => hom i (sub i hi))]
    exact (pairSum A d).trans cap
  have ub (i : ℕ) (hi : i < d) : u i ≤ 8/((starts A i).card:ℝ) :=
    (upper i hi).trans (uniform_le hn hx A i (by exact_mod_cast complete i hi))
  have z : u 0 ≤ 8 := (ub 0 (by omega)).trans
    (div_le_self (by norm_num) (by exact_mod_cast complete 0 (by omega)))
  have num : loss d u ≤ 8*(1/(d:ℝ) + ∑ i ∈ Pos d, wt d i / U.count i) := by
    unfold loss
    rw [mul_add,mul_sum]
    apply add_le_add
    · rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right z (by positivity)
    · apply sum_le_sum
      intro i hi
      rw [hom _ (sub i hi),← mul_div_assoc,mul_comm (8:ℝ),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ub i (sub i hi)) (wtFacts hd i hi).2.1
  refine U.finite_ma hd q qd hn hx cnt budget (fun i hi => pv i (sub i hi)) ?_
    (loss_lower hd pu).2.le (loss_lower hd pv).2 num (loss_lower hd pv).1
  intro h hh
  obtain ⟨P,hp,he⟩ := obs h hh
  exact ⟨P,by rw [U.variance2_eq_maVariance]; linarith,he⟩

#print axioms corr_eq_cov
#print axioms loss_lower
#print axioms homometric_ma
end Joint.Runs
