import GaussianGreedy
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A : Type} [Fintype A] [Nonempty A]
variable {v : A → Space I} {x y : Space I} {b : ℝ}

private lemma rec_step {x y b t : ℝ} (hb : 0 ≤ b) (ht : 1 ≤ t)
    (h : y ≤ (1-2/(t+2))*x + (2/(t+2))^2*(4*b))
    (ih : (t+1)*x ≤ 16*b) : (t+2)*y ≤ 16*b := by
  have hp : 0 < t := by linarith
  have d : (t+2)^2*y ≤ t*(t+2)*x + 16*b := by
    refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
    apply le_of_eq
    field_simp
    ring
  have g := mul_le_mul_of_nonneg_left ih (show 0 ≤ t*(t+2) by positivity)
  have f := mul_le_mul_of_nonneg_left d (show 0 ≤ t+1 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (t+1)*(t+2) by positivity)
  linarith

lemma total (hx : Hull v x) (h : ∀ a, norm (v a) ≤ b) (hb : 0 ≤ b)
    (y : Space I) (m : ℕ) :
    ((m:ℝ)+2)*(err (greedy v y (m+1)) y - err x y) ≤ 16*b := by
  induction m with
  | zero =>
    have d := gap hx h y 0
    norm_num [step] at d ⊢
    linarith
  | succ m ih =>
    have d := gap hx h y (m+1)
    apply rec_step hb (by simp) d
    simpa [add_assoc,one_add_one_eq_two] using ih

def proj (v : A → Space I) (b : ℝ) (y : Space I) :=
  greedy v y ((exists_nat_gt (16*b)).choose + 1)

lemma prox (hx : Hull v x) (h : ∀ a, norm (v a) ≤ b) (hb : 0 ≤ b)
    (y : Space I) (B : ℝ) (hd : ∀ a, |dot (fun i => y i-x i) (v a)| ≤ B) :
    err (proj v b y) x ≤ 1 + 4*B := by
  let m := (exists_nat_gt (16*b)).choose
  let z := greedy v y (m+1)
  have small : err z y - err x y ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+2 by positivity)
    refine (total hx h hb y m).trans ?_
    have d : 16*b < (m:ℝ) := (exists_nat_gt (16*b)).choose_spec
    linarith
  have e : err z x = err z y - err x y +
      2*(dot (fun i => y i-x i) z - dot (fun i => y i-x i) x) := by
    simp only [err,dot,←sum_sub_distrib,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hz : Hull v z := inside _ _ _
  change err z x ≤ _
  linarith only [e,small,(abs_le.mp (envelope hx _ hd)).1,(abs_le.mp (envelope hz _ hd)).2]

#print axioms prox
end LinearCode.Gauss
