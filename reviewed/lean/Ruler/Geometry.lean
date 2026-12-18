import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Basic
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
abbrev Marks := Finset ℤ
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

def P (S : Marks) (h : ℤ) := S.filter fun x => x+h ∈ S
def m (S : Marks) (h : ℤ) : ℝ := (P S h).card
def N (S : Marks) (h t : ℤ) := m (P S h) t
def gap (p : ℤ × ℤ) := p.2-p.1
def H (D : Marks) := (D ×ˢ D).image gap
def size (S : Marks) : ℝ := S.card
def Complete (D S : Marks) := S ⊆ D ∧ ∀ h ∈ H D, 0 < m S h
def Homo (A B : Marks) := ∀ h, m A h = m B h
def W (D S : Marks) := ∑ h ∈ H D, m D h / m S h

@[simp] lemma memP {x : ℤ} : x ∈ P S h ↔ x ∈ S ∧ x+h ∈ S := mem_filter
@[simp] lemma Pzero : P S 0 = S := by ext; simp
@[simp] lemma mzero : m S 0 = size S := by simp [m,size]
@[simp] lemma Nzero : N S 0 t = m S t := by simp [N]
lemma mnn (S : Marks) (h : ℤ) : 0 ≤ m S h := Nat.cast_nonneg _
lemma mle (S : Marks) (h : ℤ) : m S h ≤ size S :=
  Nat.cast_le.mpr (card_filter_le ..)
lemma Nle (S : Marks) (h t : ℤ) : N S h t ≤ m S h := mle (P S h) t
lemma Nnn (S : Marks) (h t : ℤ) : 0 ≤ N S h t := mnn _ _

lemma meven (S : Marks) (t : ℤ) : m S (-t) = m S t := by
  have e : (P S (-t)).card = (P S t).card := by
    apply card_bij' (fun x _ => x+ -t) (fun y _ => y+t)
    · intro x hx; simpa using (memP.mp hx).symm
    · intro y hy; simpa using (memP.mp hy).symm
    · intro; intro; omega
    · intro; intro; omega
  exact congrArg Nat.cast e

lemma mstrict (ht : t ≠ 0) (p : 0 < size S) : m S t + 1 ≤ size S := by
  have n := card_pos.mp (Nat.cast_pos.mp p : 0 < S.card)
  have lt : (P S t).card < S.card := by
    apply card_lt_card
    refine ⟨filter_subset ..,fun s => ?_⟩
    rcases lt_or_gt_of_ne ht with l|l
    · have e := min'_le S _ (memP.mp (s (min'_mem S n))).2
      omega
    · have e := le_max' S _ (memP.mp (s (max'_mem S n))).2
      omega
  unfold m size
  exact_mod_cast (show (P S t).card+1 ≤ S.card from lt)

/-- Summing every signed multiplicity counts all ordered pairs exactly once. -/
lemma fiber (S : Marks) (h : ℤ) :
    ((S ×ˢ S).filter fun p => gap p = h).card = (P S h).card := by
  apply card_bij' (fun p _ => p.1) (fun x _ => (x,x+h))
  · rintro ⟨x,y⟩ e
    simp only [mem_filter,mem_product,gap] at e
    exact memP.mpr ⟨e.1.1, by rw [show x+h=y by omega]; exact e.1.2⟩
  · intro x hx
    simpa [gap] using memP.mp hx
  · rintro ⟨x,y⟩ e
    simp only [mem_filter,mem_product,gap] at e
    simp only [Prod.mk.injEq]; exact ⟨trivial,by omega⟩
  · intros; rfl

lemma total (sub : S ⊆ D) : ∑ h ∈ H D, m S h = size S ^ 2 := by
  have eq : ((S ×ˢ S).filter fun p => gap p ∈ H D) = S ×ˢ S := by
    apply filter_true_of_mem
    intro p hp
    exact mem_image_of_mem gap (mem_product.mpr ⟨sub (mem_product.mp hp).1,sub (mem_product.mp hp).2⟩)
  have u := sum_card_fiberwise_eq_card_filter (S ×ˢ S) (H D) gap
  simp only [eq,card_product,fiber] at u
  unfold m size
  rw [← Nat.cast_sum,u,Nat.cast_mul,sq]

lemma posWeight (e : h ∈ H D) : 0 < m D h := by
  obtain ⟨⟨x,y⟩,p,rfl⟩ := mem_image.mp e
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,memP.mpr
    ⟨(mem_product.mp p).1,by simpa [gap] using (mem_product.mp p).2⟩⟩)

lemma Wnn (D S : Marks) : 0 ≤ W D S :=
  sum_nonneg fun _ _ => div_nonneg (mnn ..) (mnn ..)

theorem coverage (c : Complete D S) (pos : 0 < size D) :
    size D ^ 3 ≤ W D S * size S ^ 2 := by
  have q := sum_sq_le_sum_mul_sum_of_sq_eq_mul (H D) (r:=m D)
    (f:=fun h => m D h / m S h) (g:=fun h => m D h * m S h)
    (fun i _ => div_nonneg (mnn ..) (mnn ..))
    (fun i _ => mul_nonneg (mnn ..) (mnn ..)) (by
      intro i hi
      have n := (c.2 i hi).ne'
      field_simp
      ring)
  have l : (∑ i ∈ H D, m D i * m S i) ≤ size D * size S ^ 2 := by
    rw [← total (D:=D) c.1,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (mle D i) (mnn S i)
  rw [total (Subset.refl D)] at q
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = (size D ^ 2)^2 := by ring
    _ ≤ W D S * (size D * size S ^ 2) := le_trans q
      (mul_le_mul_of_nonneg_left l (Wnn ..))
    _ = _ := by ring

theorem capRatio (c : Complete D S) (pos : 0 < size D) {K : ℝ}
    (budget : size S ≤ K) :
    size D ≤ W D S * (K / size D)^2 := by
  have s := coverage c pos
  have l : size S^2 ≤ K^2 := by
    have n : 0 ≤ size S := Nat.cast_nonneg _
    nlinarith
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos pos 2)]
  exact le_trans (by linarith : size D * size D^2 ≤ W D S * size S^2)
    (mul_le_mul_of_nonneg_left l (Wnn ..))
#print axioms coverage
end Ruler

