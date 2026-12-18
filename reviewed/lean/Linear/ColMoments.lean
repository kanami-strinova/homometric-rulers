import First
import ExchangeCap
open Finset
noncomputable section
namespace LinearCode.Law
variable {V B : Type} [Zero V] [Fintype V] [DecidableEq V] [Fintype B]

variable [Nonempty B] {F : B → V → V} {q : ℝ}

def colM (F : B → V → V) (y : V) := ∑ u ∈ rows V, mean F u y

omit [Nonempty B] in
lemma center (F : B → V → V) (b : B) (y : V) :
    T F b y = S F b y - colM F y := by simp only [T,D,sum_sub_distrib,S,colM]

lemma total_S (F : B → V → V) (y : V) :
    ∑ b, S F b y = num B * colM F y := by
  unfold S colM
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun u _ => sum_H F u y

lemma total_zero (F : B → V → V) (b : B) : ∑ y, T F b y = 0 := by
  unfold T
  rw [sum_comm]
  apply sum_eq_zero
  intro u _
  simp [D,sum_sub_distrib,mean_sum,H]

lemma center0 (hz : ∀ b, S F b 0 = q-1) (b : B) : T F b 0 = 0 := by
  have h := total_S F 0
  simp only [hz,sum_const,nsmul_eq_mul,card_univ] at h
  exact (center F b 0).trans (sub_eq_zero.mpr ((hz b).trans
    (mul_left_cancel₀ (numpos B).ne' h)))

lemma otherM (hs : PairSymm F) (hp : 1 < P V) (hq : 1 ≤ q)
    (hz : ∀ b, S F b 0 = q-1) {y : V} (hy : y ≠ 0) : colM F y ≤ 1 := by
  unfold colM
  apply le_of_mul_le_mul_left _ (show 0 < P V by linarith)
  rw [mul_sum,mul_one]
  calc
    _ ≤ ∑ _u ∈ rows V, (1:ℝ) := by
      apply sum_le_sum
      intro u hu
      apply le_of_mul_le_mul_left _ (show 0 < P V by linarith)
      rw [mean_other hs hp hz (mem_erase.mp hu).1 hy]
      linarith
    _ = P V := by rw [sum_const,nsmul_eq_mul,mul_one]

lemma diagT (hs : PairSymm F) (hp : 1 < P V) (hq : 1 ≤ q)
    (hz : ∀ b, S F b 0 = q-1)
    (hy : ∀ b y, y ≠ 0 → S F b y = 0 ∨ S F b y = q) (y : V) :
    ∑ b, (T F b y)^2 ≤ num B*q := by
  have pos := numpos B
  have qp : 0 ≤ q := by linarith
  by_cases h : y=0
  · subst y; simp only [center0 hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
    exact mul_nonneg pos.le qp
  have sq (b : B) : (T F b y)^2 =
      (q-2*colM F y)*S F b y + (colM F y)^2 := by
    rw [center]; rcases hy b y h with e|e <;> rw [e] <;> ring
  simp only [sq,sum_add_distrib,←mul_sum,total_S,sum_const,card_univ,nsmul_eq_mul]
  change _ + num B * _ ≤ _
  apply le_trans (b:=num B * (q * colM F y))
  · linarith only [mul_nonneg pos.le (sq_nonneg (colM F y))]
  · exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right qp (otherM hs hp hq hz h)) pos.le

theorem capT (hs : PairSymm F) (hp : 1 < P V) (hq : 1 ≤ q)
    (hz : ∀ b, S F b 0 = q-1)
    (hy : ∀ b y, y ≠ 0 → S F b y = 0 ∨ S F b y = q) (x : V → ℝ) :
    (P V-1) * (∑ b, (∑ y, T F b y*x y)^2) ≤ P V*(num B*q)*RowCov.energy univ x := by
  refine RowCov.exchange_cap (T F) _ (mul_nonneg (numpos B).le (by linarith))
    hp (center0 hz) (total_zero F) (diagT hs hp hq hz hy) ?_ x
  intro u v w z hu hv hw hz' ne ne'
  obtain ⟨p,_,e,e',_,⟨f,he⟩⟩ := hs u v w z hu hv hw hz' ne ne'
  have h (y : V) (a : y ≠ 0) (d : p y ≠ 0) (b : B) :
      T F (f b) (p y) = T F b y := by
    simp only [T,D,H,he,Equiv.apply_eq_iff_eq,mean_output hs hp _ d a]
  rw [← Equiv.sum_comp f (fun b => T F b w * T F b z),←e,←e']
  simp only [h u hu (by rwa [e]),h v hv (by rwa [e'])]

#print axioms capT
end LinearCode.Law
