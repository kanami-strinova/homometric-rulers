import DirectPair
import Covariance
open Finset DirectPair Joint Rectangle Joint.Runs
noncomputable section
namespace SectionsMA

abbrev Block := ℤ × ℤ
def width (a : Block) := a.2-a.1+1
def pt (a : Block) (i : ℤ) := a.1+i-1
def blocks (S : Finset ℤ) : Finset Block :=
  (S ×ˢ S).filter fun a => a.1 ≤ a.2 ∧ a.1-1 ∉ S ∧ a.2+1 ∉ S ∧ seg a.1 a.2 ⊆ S

variable {d : ℕ} {S : Finset ℤ} {a b : Block} {x y : ℤ}
lemma properties (ha : a ∈ blocks S) :
    a.1 ≤ a.2 ∧ a.1-1 ∉ S ∧ a.2+1 ∉ S ∧ seg a.1 a.2 ⊆ S := (mem_filter.mp ha).2

lemma left_end (sp : Span S ((d:ℤ)-1)) (hx : x ∈ S) (n : ℕ) (lim : x < n) :
    ∃ u : ℤ, u ≤ x ∧ u-1 ∉ S ∧ seg u x ⊆ S := by
  induction n generalizing x with
  | zero => have := sp.2.2 x hx; omega
  | succ n ih =>
    by_cases h : x-1 ∈ S
    · obtain ⟨u,hu,q,r⟩ := ih h (by omega)
      refine ⟨u, by omega,q,?_⟩
      intro z hz
      have := mem_seg.mp hz
      by_cases he : z = x
      · exact he.symm ▸ hx
      exact r (mem_seg.mpr (by omega))
    · exact ⟨x,le_rfl,h,fun z hz => (show x=z from by have := mem_seg.mp hz; omega) ▸ hx⟩

lemma right_end (sp : Span S ((d:ℤ)-1)) (hx : x ∈ S) (n : ℕ) (lim : (d:ℤ) ≤ x+n) :
    ∃ u : ℤ, x ≤ u ∧ u+1 ∉ S ∧ seg x u ⊆ S := by
  induction n generalizing x with
  | zero => have := sp.2.2 x hx; omega
  | succ n ih =>
    by_cases h : x+1 ∈ S
    · obtain ⟨u,hu,q,r⟩ := ih h (by omega)
      refine ⟨u, by omega,q,?_⟩
      intro z hz
      have := mem_seg.mp hz
      by_cases he : z = x
      · exact he.symm ▸ hx
      exact r (mem_seg.mpr (by omega))
    · exact ⟨x,le_rfl,h,fun z hz => (show x=z from by have := mem_seg.mp hz; omega) ▸ hx⟩

theorem cover (sp : Span S ((d:ℤ)-1)) (hx : x ∈ S) :
    ∃ a ∈ blocks S, x ∈ seg a.1 a.2 := by
  have := sp.2.2 x hx
  obtain ⟨l,h1,h2,h3⟩ := left_end sp hx d (by omega)
  obtain ⟨r,h4,h5,h6⟩ := right_end sp hx d (by omega)
  refine ⟨(l,r),mem_filter.mpr ⟨mem_product.mpr ⟨h3 (mem_seg.mpr ⟨le_rfl,h1⟩),
    h6 (mem_seg.mpr ⟨h4,le_rfl⟩)⟩, le_trans h1 h4,h2,h5,?_⟩,mem_seg.mpr ⟨h1,h4⟩⟩
  intro z hz
  have z1 : l ≤ z ∧ z ≤ r := mem_seg.mp hz
  by_cases hh : z ≤ x
  · exact h3 (mem_seg.mpr ⟨z1.1,hh⟩)
  exact h6 (mem_seg.mpr (by omega))

lemma separate (ha : a ∈ blocks S) (hb : b ∈ blocks S)
    (hx : x ∈ seg a.1 a.2) (hy : y ∈ seg b.1 b.2) (near : |x-y| ≤ 1) : a = b := by
  obtain ⟨_,aa,ab,ac⟩ := properties ha
  obtain ⟨_,ba,bb,bc⟩ := properties hb
  have := mem_seg.mp hx
  have hy' := mem_seg.mp hy
  rw [abs_le] at near
  apply Prod.ext
  · rcases lt_trichotomy a.1 b.1 with h|h|h
    · exact (ba (ac (mem_seg.mpr (by omega)))).elim
    · exact h
    · exact (aa (bc (mem_seg.mpr (by omega)))).elim
  · rcases lt_trichotomy a.2 b.2 with h|h|h
    · exact (ab (bc (mem_seg.mpr (by omega)))).elim
    · exact h
    · exact (bb (ac (mem_seg.mpr (by omega)))).elim

lemma mem_pt {i : ℤ} (h : i ∈ run (width a)) : pt a i ∈ seg a.1 a.2 := by
  simp only [run,width,mem_seg] at h
  unfold pt; exact mem_seg.mpr (by omega)

theorem sum_blocks (sp : Span S ((d:ℤ)-1)) (f : ℤ → ℝ) :
    ∑ x ∈ S, f x = ∑ a ∈ blocks S, ∑ i ∈ run (width a), f (pt a i) := by
  trans ∑ x ∈ S, ∑ a ∈ blocks S, if x ∈ seg a.1 a.2 then f x else 0
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨a,ha,hax⟩ := cover sp hx
    rw [sum_eq_single_of_mem a ha, if_pos hax]
    intro b hb ne
    exact if_neg fun h => ne (separate hb ha h hax (by simp))
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [←sum_filter,show S.filter (fun x => x ∈ seg a.1 a.2) = seg a.1 a.2 by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => (properties ha).2.2.2 hx]
  symm
  apply sum_bij' (fun i _ => pt a i) (fun x _ => x-a.1+1)
  · exact fun _ hi => mem_pt hi
  · intro x hx; have := mem_seg.mp hx
    simp only [run,mem_seg,width]; omega
  · intro i _; unfold pt; omega
  · intro i _; unfold pt; omega
  · intro i _; rfl

def layout (S : Finset ℤ) : Runs (Block × Block) where
  rect := blocks S ×ˢ blocks S
  r k := width k.1
  s k := width k.2
  off k := k.1.1 - k.2.1
  hr k hk := by have := (properties (mem_product.mp hk).1).1; unfold width; omega
  hs k hk := by have := (properties (mem_product.mp hk).2).1; unfold width; omega

theorem split_sum (sp : Span S ((d:ℤ)-1)) (f : Kernel) :
    ∑ x ∈ S, ∑ y ∈ S, f x y =
    ∑ k ∈ (layout S).rect, ∑ i ∈ run (width k.1), ∑ j ∈ run (width k.2),
      f (pt k.1 i) (pt k.2 j) := by
  rw [sum_blocks sp]
  simp only [layout,sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s:=blocks S)]
  exact sum_congr rfl fun i _ => sum_blocks sp (f (pt a i))

#print axioms cover
#print axioms separate
#print axioms split_sum
end SectionsMA

