import Coordinates
open Finset DirectPair Joint Rectangle Joint.Runs Lower
noncomputable section
namespace SectionsMA

variable {d : ℕ} {S : Finset ℤ}

lemma local_sum (sp : Span S ((d:ℤ)-1)) {a : Block} (ha : a ∈ blocks S)
    {i : ℤ} (hi : i ∈ run (width a)) (δ : ℝ) (g : ℤ → ℝ) :
    (∑ x ∈ S, g x * maCov δ (pt a i) x) =
    ∑ u ∈ run (width a), g (pt a u) * maCov δ i u := by
  rw [sum_blocks sp,sum_eq_single_of_mem a ha]
  · refine sum_congr rfl fun u _ => ?_
    simp only [maCov,pt,show a.1+i-1-(a.1+u-1)=i-u by omega,
      show a.1+i-1=a.1+u-1 ↔ i=u by omega]
  intro b hb ne
  refine sum_eq_zero fun j hj => ?_
  have f : ¬ |pt a i - pt b j| ≤ 1 := fun ht =>
    ne (separate ha hb (mem_pt hi) (mem_pt hj) ht).symm
  have h : pt a i ≠ pt b j := fun h => f (by rw [h]; simp)
  simp [maCov,h,show |pt a i - pt b j| ≠ 1 from fun e => f e.le]

def action (S : Finset ℤ) (δ : ℝ) (R : Kernel) : Kernel :=
  fun x y => ∑ u ∈ S, (∑ v ∈ S, R u v * maCov δ y v) * maCov δ x u

theorem energy_split (sp : Span S ((d:ℤ)-1)) (δ : ℝ) (R : Kernel) :
    (layout S).maVariance (pieces R) δ =
    2 * ∑ x ∈ S, ∑ y ∈ S, R x y * action S δ R x y := by
  rw [split_sum sp]
  unfold maVariance dot
  congr 1
  refine sum_congr rfl fun k hk => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  obtain ⟨ha,hb⟩ := mem_product.mp hk
  unfold action
  rw [local_sum sp ha hi]
  simp_rw [local_sum sp hb hj]
  rfl


theorem action_formula (S : Finset ℤ) (δ : ℝ) (W : Coeff) (x y : ℤ) :
    action S δ (symmW W) x y = ∑ q ∈ pairs S, W q * (cov δ (x,y) q / 2) := by
  unfold action
  simp only [sum_mul,mul_assoc]
  rw [fold_pairs S W (fun u v => maCov δ y v * maCov δ x u)]
  refine sum_congr rfl fun q _ => ?_
  simp only [Lower.cov]
  ring

theorem cost_eq (sp : Span S ((d:ℤ)-1)) (δ : ℝ) (W : Coeff) :
    (layout S).maVariance (pieces (symmW W)) δ = risk S δ W := by
  rw [energy_split sp,fold_pairs,risk,Lower.cross,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [action_formula,action_formula,←sum_add_distrib,div_eq_mul_inv _ 2,sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [Lower.cov]
  ring

#print axioms energy_split
#print axioms cost_eq
end SectionsMA

