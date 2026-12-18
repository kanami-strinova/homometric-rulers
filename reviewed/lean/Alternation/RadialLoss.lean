import Stage
open Finset
noncomputable section
namespace Ranking.Thickening

/- Matrix entries can be indexed by Fin d × Fin d, or by any finite type. -/
variable {I : Type} [Fintype I]
abbrev Arr (I : Type) := I → ℝ
def energy (a : Arr I) := ∑ i, (a i)^2
def loss (a b : Arr I) := ∑ i, (a i - b i)^2

lemma loss_nn (a b : Arr I) : 0 ≤ loss a b :=
  sum_nonneg (fun _ _ => sq_nonneg _)

variable {a b c : Arr I} {d t : ℝ}

lemma loss_cap (ha : energy a ≤ d) (hb : energy b ≤ d) : loss a b ≤ 4*d := by
  have h : loss a b ≤ 2 * energy a + 2 * energy b := by
    simp only [loss,energy,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (a i + b i)]
  linarith

/-- A radial retraction, defined by a rational formula. For a point
    outside the ball it actually lands inside. This avoids needing the
    metric projection or a square root of a sum of squares. -/
def clip (d : ℝ) (a : Arr I) : Arr I :=
  if energy a ≤ d then a else fun i => d / energy a * a i

lemma clip_ok (a : Arr I) (hd : 0 < d) (hb : energy b ≤ d) :
    energy (clip d a) ≤ d ∧ loss (clip d a) b ≤ loss a b := by
  unfold clip
  split
  · exact ⟨by assumption,le_rfl⟩
  rename_i h
  have hp := lt_of_le_of_lt hd.le (lt_of_not_ge h)
  let u := d / energy a
  have uq : u ≤ 1 := (div_le_one hp).mpr (lt_of_not_ge h).le
  have ue : u * energy a = d := div_mul_cancel₀ _ hp.ne'
  change energy (fun i => u * a i) ≤ d ∧ loss (fun i => u * a i) b ≤ loss a b
  constructor
  · have t : energy (fun i => u * a i) = u * (u * energy a) := by
      simp only [energy,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [t,ue]
    exact mul_le_of_le_one_left hd.le uq
  have t : loss (fun i => u * a i) b =
      u * loss a b + (1-u) * (energy b - u * energy a) := by
    simp only [loss,energy,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [t,ue]
  exact (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr uq) (sub_nonpos.mpr hb))).trans
      (mul_le_of_le_one_left (loss_nn a b) uq)

/-- One-sided Lipschitz estimate, sufficient for an upper risk bound. -/
lemma loss_change (ha : energy a ≤ d) (hb : energy b ≤ d) (hc : energy c ≤ d)
    (ht : 0 < t) (dist : loss b c ≤ d*t^2) :
    loss a c ≤ loss a b + 4*d*t := by
  have h : 8*t * (loss a c - loss a b) ≤
      2*t^2 * (loss a c + loss a b) + 16 * loss b c := by
    simp only [loss,←sum_sub_distrib,←sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (t*((a i-c i)+(a i-b i))-4*(b i-c i)),
      sq_nonneg (t*(b i-c i))]
  have cap := mul_le_mul_of_nonneg_left (add_le_add (loss_cap ha hc) (loss_cap ha hb))
    (show 0 ≤ 2*t^2 by positivity)
  apply le_of_mul_le_mul_left _ ht
  linarith only [h,cap,dist]

lemma loss_change_abs (ha : energy a ≤ d) (hb : energy b ≤ d) (hc : energy c ≤ d)
    (ht : 0 < t) (dist : loss b c ≤ d*t^2) :
    |loss a c - loss a b| ≤ 4*d*t := by
  have e : loss c b = loss b c := sum_congr rfl fun i _ => by ring
  have l := loss_change ha hb hc ht dist
  have r := loss_change ha hc hb ht (e.le.trans dist)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms clip_ok
#print axioms loss_change_abs
end Ranking.Thickening
