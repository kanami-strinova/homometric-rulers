import Lower
import Mathlib.Data.Fintype.EquivFin
namespace AllMean
open Finset
variable {p s n b : ℕ}

noncomputable def pad (f : Fin s × Fin b ↪ Fin p) (x : Fin s × Fin b → ℝ) :=
  Function.extend f x (fun _ => 0)

lemma inside (f : Fin s × Fin b ↪ Fin p) (x : Fin s × Fin b → ℝ) (j : Fin s × Fin b) :
    pad f x (f j) = x j := f.injective.extend_apply _ _ _

lemma outside (f : Fin s × Fin b ↪ Fin p) (x : Fin s × Fin b → ℝ) (i : Fin p)
    (hi : i ∉ univ.image f) : pad f x i = 0 := by
  exact Function.extend_apply' _ _ _ (fun ⟨j,hj⟩ => hi (mem_image.mpr ⟨j,mem_univ _,hj⟩))

lemma sq_restrict (f : Fin s × Fin b ↪ Fin p) (x : Fin p → ℝ) :
    ∑ j, (x (f j))^2 ≤ ∑ i, (x i)^2 := by
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (f:=fun i => (x i)^2) (by intros; exact sq_nonneg _)
  rwa [sum_image f.injective.injOn] at h

lemma project (f : Fin s × Fin b ↪ Fin p) (x m : Fin s × Fin b → ℝ) (u : Fin p → ℝ) :
    ∑ i, u i * (pad f x i - pad f m i) = ∑ j, u (f j) * (x j - m j) := by
  rw [← sum_subset (subset_univ (univ.image f))
    (fun i _ hi => by rw [outside _ _ i hi, outside _ _ i hi]; ring),sum_image f.injective.injOn]
  simp only [inside]

abbrev Rule (p n : ℕ) := (Fin n → Fin p → ℝ) → Fin p → ℝ

noncomputable def obsValue (f : Fin s × Fin b ↪ Fin p) (q h : ℝ)
    (y : Fin s × Fin b → Bool) := pad f (fun j => value q h (y j))

noncomputable def paddedRisk (f : Fin s × Fin b ↪ Fin p)
    (q h : ℝ) (pos : Signal s b) (g : Rule p n) :=
  ∑ y, obsLaw q pos y * (∑ i, (g (fun l => obsValue f q h (y l)) i -
     pad f (target h pos) i)^2)

theorem lower_all_dimensions (hn : 1 ≤ n) (_hs : 1 ≤ s) (hb : 2 ≤ p/s) :
    ∃ (f : Fin s × Fin (p/s) ↪ Fin p) (q h : ℝ),
      0 < q ∧ q < 1 ∧ (↑(p/s : ℕ) : ℝ)*q^n=1 ∧ 0<h ∧ q*h^2=1-q ∧
      (∀ pos : Signal s (p/s),
        (∑ y : Obs s (p/s) n, obsLaw q pos y) = 1 ∧
        (∀ y : Obs s (p/s) n, 0 ≤ obsLaw q pos y) ∧
        (univ.filter (fun i => pad f (target h pos) i ≠ 0)).card ≤ s ∧
        (∀ i, 0 ≤ pad f (target h pos) i) ∧
        (∀ i, (∑ y, likelihood1 (fun r : Fin s × Fin (p/s) => prob q (pos r.1) r.2) y *
          obsValue f q h y i) = pad f (target h pos) i) ∧
        (∀ u : Fin p → ℝ,
          (∑ y, likelihood1 (fun r : Fin s × Fin (p/s) => prob q (pos r.1) r.2) y *
            (∑ i, u i * (obsValue f q h y i-pad f (target h pos) i))^2) ≤ ∑ i, (u i)^2)) ∧
      (∀ g : Rule p n, ∃ pos, (s:ℝ)*((1/q)-1)/4 ≤ paddedRisk f q h pos g) := by
  have hl : Fintype.card (Fin s × Fin (p/s)) ≤ Fintype.card (Fin p) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_div_le p s
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hl
  obtain ⟨q,h,hq,hq',he,hh,hh',hm,hg⟩ := finite_variance_lower hn hb s
  refine ⟨f,q,h,hq,hq',he,hh,hh',?_,?_⟩
  · intro pos
    obtain ⟨hw,hw',h₁,h₂,h₃,h₄⟩ := hm pos
    refine ⟨hw,hw',?_,?_,?_,?_⟩
    · have e : (univ.filter (fun i => pad f (target h pos) i ≠ 0)) ⊆
        (univ.filter (fun r => target h pos r ≠ 0)).image f := by
        intro i hi
        have hic := (mem_filter.mp hi).2
        by_cases ht : i ∈ univ.image f
        · obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
          rw [inside] at hic
          exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hic⟩,rfl⟩
        · exact (hic (outside _ _ i ht)).elim
      exact (card_le_card e).trans (card_image_le.trans h₁)
    · intro i
      by_cases ht : i ∈ univ.image f
      · obtain ⟨r,_,rfl⟩ := mem_image.mp ht
        rw [inside]
        exact h₂ r
      · rw [outside _ _ i ht]
    · intro i
      by_cases ht : i ∈ univ.image f
      · obtain ⟨r,_,rfl⟩ := mem_image.mp ht
        simp only [obsValue,inside]
        exact h₃ r
      · simp [obsValue,outside _ _ i ht]
    · intro u
      simp only [obsValue,project]
      exact (h₄ (fun r => u (f r))).trans (sq_restrict f u)
  · intro g
    let est : Estimate s (p/s) n := fun x i j => g (fun l => pad f (x l)) (f (i,j))
    obtain ⟨pos,hpos⟩ := hg est
    refine ⟨pos,hpos.trans ?_⟩
    unfold realRisk risk paddedRisk
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ ((hm pos).2.1 y)
    have e := sq_restrict f (fun i => g (fun l => obsValue f q h (y l)) i - pad f (target h pos) i)
    simp only [inside] at e
    rw [← univ_product_univ, sum_product] at e
    exact e

#print axioms lower_all_dimensions
end AllMean


