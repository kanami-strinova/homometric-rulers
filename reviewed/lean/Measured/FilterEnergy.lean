import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace PriorCheck.Branch

/-- The positive-degree energy of the retained and correction terms.
The error budget bounds the sum of norms, with no independence condition. -/
theorem filter_energy {E e : ℕ → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (hE : ∀ j, 0 ≤ E j) (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hb : ∑' j, e j ≤ R)
    (hp : ∀ j, E j ≤ 2*(R^2 * (1/2:ℝ)^(j+1)) + 2*(e j)^2) :
    Summable E ∧ ∑' j, E j ≤ 4*R^2 := by
  have geom : HasSum (fun j : ℕ => (1/2:ℝ)^(j+1)) 1 := by
    have h := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
    simpa only [pow_succ,show ((1:ℝ)-1/2)⁻¹*(1/2) = 1 by norm_num] using h
  have total := ((geom.mul_left (R^2)).mul_left 2).add ((hs.hasSum.mul_left R).mul_left 2)
  have point (j : ℕ) : E j ≤ 2*(R^2 * (1/2:ℝ)^(j+1)) + 2*(R*e j) := by
    apply (hp j).trans
    have bound := (hs.le_tsum j (fun i _ => he i)).trans hb
    rw [pow_two (e j)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right bound (he j)) (by norm_num))
  have good := Summable.of_nonneg_of_le hE point total.summable
  refine ⟨good,(good.tsum_le_tsum point total.summable).trans ?_⟩
  rw [total.tsum_eq]
  linarith [mul_le_mul_of_nonneg_left hb hr]

theorem degree_control {X : Type*} [SeminormedAddCommGroup X]
    {x y : X} {e a : ℝ} (base : ‖y‖^2 ≤ a) (err : ‖x-y‖ ≤ e) :
    ‖x‖^2 ≤ 2*a+2*e^2 := by
  have u := norm_le_norm_add_norm_sub y x
  rw [norm_sub_rev] at u
  have v := u.trans (add_le_add_left err _)
  have sq := pow_le_pow_left₀ (norm_nonneg x) v 2
  nlinarith [sq_nonneg (‖y‖-e)]

theorem filtered_vectors {X : ℕ → Type*} [∀ j, SeminormedAddCommGroup (X j)]
    (x y : ∀ j, X j) {e : ℕ → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (hs : Summable e) (hb : ∑' j, e j ≤ R)
    (base : ∀ j, ‖y j‖^2 ≤ R^2 * (1/2:ℝ)^(j+1))
    (err : ∀ j, ‖x j - y j‖ ≤ e j) :
    Summable (fun j => ‖x j‖^2) ∧ ∑' j, ‖x j‖^2 ≤ 4*R^2 :=
  filter_energy hr (fun _ => sq_nonneg _) (fun j => (norm_nonneg _).trans (err j))
    hs hb (fun j => degree_control (base j) (err j))

#print axioms filter_energy
#print axioms degree_control
#print axioms filtered_vectors
end PriorCheck.Branch