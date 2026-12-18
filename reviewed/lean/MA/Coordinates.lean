import Intervals
import LowerModel
open Finset DirectPair Joint Rectangle Joint.Runs Lower
noncomputable section
namespace SectionsMA
variable {d : ℕ} {S : Finset ℤ}
def pieces (R : Kernel) (k : Block × Block) : Kernel := fun i j =>
  R (pt k.1 i) (pt k.2 j)

theorem lag_formula (sp : Span S ((d:ℤ)-1)) (R : Kernel) (t : ℕ) :
    (layout S).lag (pieces R) t =
    ∑ x ∈ S, ∑ y ∈ S, R x y * spike (t:ℤ) (y-x) := by
  rw [split_sum sp]
  unfold Joint.Runs.lag dot
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pieces,Joint.Runs.diag,shift,layout,pt,spike]
  split_ifs <;> first | rfl | omega

lemma dot_count (r s t : ℤ) :
    dot r s (fun _ _ => 1) (fun i j => spike t (j-i)) = (len r s t:ℝ) := by
  have eq (i : ℤ) : (∑ j ∈ run s, (1:ℝ) * spike t (j-i)) =
      if i+t ∈ run s then 1 else 0 := by
    simp only [spike,one_mul,show ∀ j : ℤ, j-i=t ↔ j=i+t by intro j; omega]
    simp
  unfold dot
  simp only [eq,←sum_filter]
  rw [show (run r).filter (fun i => i+t ∈ run s) = rows r s t by
    ext i; rw [mem_filter,rows_iff]]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast len_card r s t

theorem count_eq (sp : Span S ((d:ℤ)-1)) (t : ℕ) :
    (layout S).count t = ((starts S t).card:ℝ) := by
  trans (layout S).lag (pieces (fun _ _ => 1)) t
  · unfold Joint.Runs.lag Joint.Runs.count
    exact sum_congr rfl fun _ _ => (dot_count _ _ _).symm
  rw [lag_formula sp]
  have eq (x : ℤ) : (∑ y ∈ S, (1:ℝ)*spike (t:ℤ) (y-x)) =
      if x+(t:ℤ) ∈ S then 1 else 0 := by
    simp only [spike,one_mul,show ∀ y : ℤ, y-x=t ↔ y=x+(t:ℤ) by intro y; omega]
    simp
  simp only [eq,←sum_filter,starts,sum_const,nsmul_eq_mul,mul_one]


def symmW (W : Coeff) : Kernel := fun x y =>
  ((if x ≤ y then W (x,y) else 0) + (if y ≤ x then W (y,x) else 0))/2

theorem fold_pairs (S : Finset ℤ) (W : Coeff) (f : Kernel) :
    (∑ x ∈ S, ∑ y ∈ S, symmW W x y * f x y) =
    ∑ p ∈ pairs S, W p * ((f p.1 p.2 + f p.2 p.1)/2) := by
  let L : Kernel := fun x y => if x ≤ y then W (x,y)*f x y/2 else 0
  let R : Kernel := fun x y => if y ≤ x then W (y,x)*f x y/2 else 0
  have eq (x y : ℤ) : symmW W x y * f x y = L x y + R x y := by
    unfold symmW L R; split_ifs <;> ring
  simp only [eq,sum_add_distrib]
  rw [sum_comm (f:=R),←sum_add_distrib,pairs,sum_filter,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold L R
  simp only
  split <;> ring

theorem lag_weight (sp : Span S ((d:ℤ)-1)) (W : Coeff) {t : ℕ} (ht : 0 < t) :
    (layout S).lag (pieces (symmW W)) t = mean S W t /2 := by
  rw [lag_formula sp, fold_pairs S W (fun x y => spike (t:ℤ) (y-x)),
    mean,bin,sum_filter,div_eq_mul_inv (∑ a ∈ pairs S, _),sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have := (mem_filter.mp hp).2
  simp only [Lower.lag,spike]
  split_ifs <;> first | omega | ring1

#print axioms count_eq
#print axioms fold_pairs
#print axioms lag_weight
end SectionsMA

