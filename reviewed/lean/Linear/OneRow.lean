import First
open Finset
noncomputable section
namespace LinearCode.Law
variable {V B : Type} [Zero V] [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]
    {F : B → V → V} {q : ℝ}

/-- The output probability is bounded by q/P in each column,
    including the distinguished column labelled zero. -/
lemma point_max (hq : 1 ≤ q) (hs : PairSymm F) (hp : 1 < P V)
    (hz : ∀ b, S F b 0 = q-1) (u : V) (hu : u ∈ rows V) (y : V) :
    P V * mean F u y ≤ q := by
  have ne := (mem_erase.mp hu).1
  by_cases z : y = 0
  · rw [z,mean0 hs hp hz ne]
    linarith
  have pos : 0 < P V := by linarith
  apply le_of_mul_le_mul_left _ pos
  rw [mean_other hs hp hz ne z]
  linarith [mul_le_mul_of_nonneg_left hq pos.le]

omit [Zero V] in
lemma one_hot_sum (F : B → V → V) (u : V) (x : V → ℝ) :
    (∑ b, x (F b u)) = ∑ y, num B * mean F u y * x y := by
  simp only [←sum_H,sum_mul]
  rw [sum_comm]
  simp [H,ite_mul]

omit [Zero V] in
/-- The exact centered second moment equals the raw second moment
    minus the squared mean, summed over all equally likely matrices. -/
lemma center_one_row (F : B → V → V) (u : V) (x : V → ℝ) :
    (∑ b, (∑ y, D F b u y * x y)^2) =
      (∑ y, num B * mean F u y * (x y)^2) - num B * (∑ y, mean F u y * x y)^2 := by
  let m := ∑ y, mean F u y * x y
  have raw : (∑ b, x (F b u)) = num B * m := by
    rw [one_hot_sum]
    simp only [m,mul_sum,mul_assoc]
  have c (b : B) : (∑ y, D F b u y * x y)^2 =
      (x (F b u))^2 - 2 * m * x (F b u) + m^2 := by
    simp [D,sub_mul,sum_sub_distrib,H,ite_mul,m]
    ring
  simp only [c,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  rw [raw,one_hot_sum F u (fun z => (x z)^2)]
  unfold m num
  ring

theorem row_variance (hq : 1 ≤ q) (hs : PairSymm F) (hp : 1 < P V)
    (hz : ∀ b, S F b 0 = q-1) (u : V) (hu : u ∈ rows V) (x : V → ℝ) :
    P V * (∑ b, (∑ y, D F b u y*x y)^2) ≤ (num B*q)*RowCov.energy univ x := by
  rw [center_one_row]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg (numpos B).le (sq_nonneg _))) (by linarith : 0 ≤ P V)) ?_
  rw [RowCov.energy,mul_sum,mul_sum]
  refine sum_le_sum ?_
  intro y _
  rw [←mul_assoc,mul_left_comm (P V) (num B)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (point_max hq hs hp hz u hu y) (numpos B).le)
    (sq_nonneg _)

end LinearCode.Law
#print axioms LinearCode.Law.row_variance
