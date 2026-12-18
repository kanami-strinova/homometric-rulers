import GaussianScore
open Finset Lower Lower.Gaussian Joint.Runs
noncomputable section
namespace MAExtra

/-- Deleting exterior neighbours only increases the result on nonnegative inputs. -/
lemma row_barrier {S : Finset ℤ} {δ : ℝ} (hu : δ ≤ 1) (x : ℤ) (hx : x ∈ S)
    (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    f x - (1-δ)/2 * (f (x-1) + f (x+1)) ≤ ∑ i ∈ S, maCov δ x i * f i := by
  have split (i : ℤ) :
      maCov δ x i * f i = (if x=i then f i else 0) -
        (1-δ)/2 * ((if x-1=i then f i else 0) + (if x+1=i then f i else 0)) := by
    have e : |x-i| = 1 ↔ x-1 = i ∨ x+1 = i := by
      rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
      omega
    unfold maCov
    simp only [e]
    split_ifs <;> first | omega | ring1
  simp only [split,sum_sub_distrib,←mul_sum,sum_add_distrib,sum_ite_eq,if_pos hx]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ (1-δ)/2)
  split_ifs <;> linarith [hf (x-1),hf (x+1)]

/-- A geometric supersolution on an arbitrary finite subset of the integers.
    The pole y need not belong to the subset. -/
lemma super {S : Finset ℤ} {s δ : ℝ} (sp : 0 < s) (sq : s^2=δ) (hu : δ ≤ 1)
    (y : ℤ) (x : ℤ) (hx : x ∈ S) :
    (if x=y then s else 0) ≤ ∑ i ∈ S, maCov δ x i * (2*(1-s/2)^((i-y).natAbs)) := by
  let r := 1 - s/2
  have s1 : s ≤ 1 := by nlinarith
  have rp : 0 ≤ r := by unfold r; linarith
  let f := fun i : ℤ => 2*r^((i-y).natAbs)
  refine le_trans ?_ (row_barrier hu x hx f (fun i => by unfold f; positivity))
  by_cases eq : x=y
  · subst x
    rw [if_pos rfl]
    simp only [f,sub_self,Int.natAbs_zero,pow_zero,mul_one,
      show (y-1-y).natAbs = 1 by omega,show (y+1-y).natAbs = 1 by omega,pow_one]
    have nn : 0 ≤ δ := sq ▸ sq_nonneg s
    nlinarith [mul_nonneg nn rp, show r = 1-s/2 from rfl]
  rw [if_neg eq]
  have nn : 0 ≤ δ := sq ▸ sq_nonneg s
  have geom : 0 ≤ 2*r - (1-δ)*(1+r^2) := by
    have t : (1-r)^2 = δ/4 := by unfold r;rw [←sq]; ring
    rw [show 2*r - (1-δ)*(1+r^2) = δ + δ*r^2 - (1-r)^2 by ring, t]
    rw [show δ + δ*r^2 - δ/4 = (3/4)*δ + δ*r^2 by ring]
    exact add_nonneg (mul_nonneg (by norm_num) nn) (mul_nonneg nn (sq_nonneg r))
  have step (d : ℕ) :
      0 ≤ 2*r^(d+1) - (1-δ)/2 * (2*r^d + 2*r^(d+2)) := by
    rw [pow_add, pow_add]
    convert mul_nonneg (pow_nonneg rp d) geom using 1
    ring
  unfold f
  rcases lt_or_gt_of_ne eq with h|h
  · rw [show (x-y).natAbs = (x+1-y).natAbs + 1 by omega,
        show (x-1-y).natAbs = (x+1-y).natAbs + 2 by omega,
        add_comm (2*r^((x+1-y).natAbs+2)) (2*r^((x+1-y).natAbs))]
    exact step _
  · rw [show (x-y).natAbs = (x-1-y).natAbs + 1 by omega,
        show (x+1-y).natAbs = (x-1-y).natAbs + 2 by omega]
    exact step _

#print axioms row_barrier
#print axioms super
end MAExtra


