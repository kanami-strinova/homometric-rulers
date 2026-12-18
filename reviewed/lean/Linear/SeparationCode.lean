import RowCov
import Mathlib.Data.Fintype.Prod
open Finset
noncomputable section
namespace LinearCode
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
def away (f g : V → V) := univ.filter (fun u => f u ≠ g u)

theorem distance (f g : V → V) (af : ∀ x y, f (x+y) = f x + f y)
    (ag : ∀ x y, g (x+y) = g x + g y) (ne : f ≠ g) :
    Fintype.card V ≤ 2*(away f g).card := by
  obtain ⟨u,hu⟩ : ∃ u, f u ≠ g u := by
    by_contra! h; exact ne (funext h)
  have small : (univ.filter fun x => f x = g x).card ≤ (away f g).card := by
    apply card_le_card_of_injOn (fun x => x+u)
    · intro x hx
      have h := (mem_filter.mp hx).2
      simp [away,af,ag,h,hu]
    · intro x _ y _ eq
      exact add_right_cancel eq
  have split := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun x => f x = g x)
  simp only [card_univ] at split
  unfold away
  unfold away at small
  change _ + (univ.filter fun x => f x ≠ g x).card = _ at split
  omega

def entry (b c : ℝ) (f : V → V) (x y : V) : ℝ :=
  b * ((if f x = y then 1 else 0) - c)

omit [AddCommGroup V] in
lemma one_row (b c : ℝ) (f g : V → V) (x : V) :
    (∑ y, (entry b c f x y - entry b c g x y)^2) =
      if f x ≠ g x then 2*b^2 else 0 := by
  by_cases h : f x = g x
  · simp [entry,h]
  rw [if_pos h]
  have eq (y : V) : (entry b c f x y - entry b c g x y)^2 =
      (if f x = y then b^2 else 0) + (if g x = y then b^2 else 0) := by
    unfold entry
    split_ifs with a z
    · exact (h (a.trans z.symm)).elim
    all_goals ring
  simp only [eq,sum_add_distrib]
  simp [two_mul]

theorem packed (b c : ℝ) (f g : V → V) (af : ∀ x y, f (x+y) = f x + f y)
    (ag : ∀ x y, g (x+y) = g x + g y) (ne : f ≠ g) :
    (Fintype.card V:ℝ)*b^2 ≤
      ∑ x ∈ (univ.erase 0), ∑ y, (entry b c f x y - entry b c g x y)^2 := by
  have zf : f 0 = 0 := by simpa using (af 0 0).symm
  have zg : g 0 = 0 := by simpa using (ag 0 0).symm
  have h : (univ.erase 0).filter (fun x => f x ≠ g x) = away f g := by
    ext x
    by_cases hx : x = 0
    · simp [away,hx,zf,zg]
    simp [away,hx]
  simp only [one_row,←sum_filter,h,sum_const,nsmul_eq_mul]
  have r : (Fintype.card V:ℝ) ≤ 2*(away f g).card := by exact_mod_cast distance f g af ag ne
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg b)]

#print axioms distance
#print axioms packed
end LinearCode


