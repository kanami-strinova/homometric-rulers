import Invert
import GaussianScore
open Finset Lower Joint.Runs
noncomputable section
namespace MAExtra
variable {S : Finset ℤ} {δ : ℝ} {K : ℤ → ℤ → ℝ}

lemma comparison (hp : 0 < δ) (hu : δ ≤ 1) (f g : ℤ → ℝ)
    (sub : ∀ x ∈ S, (∑ i ∈ S, maCov δ x i*f i) ≤ ∑ i ∈ S, maCov δ x i*g i) :
    ∀ x ∈ S, f x ≤ g x := by
  intro x hx
  by_contra! bad
  let w := fun i => f i - g i
  obtain ⟨j,hj,peak⟩ := exists_max_image S w ⟨x,hx⟩
  have p : 0 < w j := (sub_pos.mpr bad).trans_le (peak x hx)
  have low : ∑ i ∈ S, maCov δ j i*w i ≤ 0 := by
    simp only [w,mul_sub,sum_sub_distrib]
    exact sub_nonpos.mpr (sub j hj)
  rw [row_identity S δ w hj] at low
  have b (l : ℤ) : (if l ∈ S then w l else 0) ≤ w j := by
    split
    next h => exact peak l h
    next => exact p.le
  have c := mul_le_mul_of_nonneg_left (add_le_add (b (j-1)) (b (j+1)))
    (show 0 ≤ (1-δ)/2 by linarith)
  have bd := (sub_nonpos.mp low).trans c
  rw [show (1-δ)/2*(w j + w j) = w j - δ*w j by ring] at bd
  exact (not_lt_of_ge bd) (sub_lt_self _ (mul_pos hp p))

theorem kernel_pos (hp : 0 < δ) (hu : δ ≤ 1) (inv : Gaussian.Inv S δ K) :
    ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y := by
  intro x hx y hy
  apply comparison hp hu (fun _ => 0) (fun i => K i y) _ x hx
  intro i hi
  rw [inv i hi y hy]
  split <;> simp

theorem kernel_sum (hp : 0 < δ) (hu : δ ≤ 1) (inv : Gaussian.Inv S δ K) :
    ∀ x ∈ S, δ*(∑ y ∈ S,K x y) ≤ 1 := by
  apply comparison hp hu (fun i => δ*∑ y ∈ S, K i y) (fun _ => 1)
  intro i hi
  have e : (∑ z ∈ S,maCov δ i z * (δ*∑ y ∈ S, K z y)) = δ := by
    simp only [mul_left_comm (maCov δ i _) δ]
    rw [←mul_sum]
    conv_lhs => arg 2; arg 2; ext z; rw [mul_sum]
    conv_lhs => arg 2; rw [sum_comm]
    rw [sum_congr rfl (g:=fun y => if i=y then (1:ℝ) else 0)
      (fun y hy => inv i hi y hy)]
    simp [hi]
  rw [e,row_identity S δ (fun _ => 1) hi]
  split_ifs <;> linarith

#print axioms comparison
#print axioms kernel_pos
#print axioms kernel_sum
end MAExtra



