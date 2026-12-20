import StripWeights
open Finset Classical
noncomputable section
namespace PriorCheck.Branch

variable {I : Type} [Fintype I] {l r b k n : ℕ}

def sectionOf (row col : I → ℕ) (r : ℕ) (h : ∀ i, row i < r ∨ col i < r) (i : I) :
    Fin (2*r) := ⟨if row i < r then row i else r + col i,by have := h i; split <;> omega⟩

def ClosedLeft (row col : I → ℕ) : Prop :=
  ∀ i, ∀ c < col i, ∃ j, row j = row i ∧ col j = c

omit [Fintype I] in
lemma encode_length (row col : I → ℕ) (h : ∀ i, row i < r ∨ col i < r)
    (full : ClosedLeft row col) (t : Fin l → I) (ht : standard row col t) (i : Fin l) :
    col (t i) ≤ r + earlier (sectionOf row col r h ∘ t) i := by
  by_cases hr : row (t i) < r
  · have ex (c : Fin (col (t i))) : ∃ j : Fin l,
        j < i ∧ sectionOf row col r h (t j) = sectionOf row col r h (t i) ∧ col (t j) = c.val := by
      obtain ⟨u,ru,cu⟩ := full _ c.val c.isLt
      obtain ⟨j,rfl⟩ := ht.1.2 u
      refine ⟨j,?_,?_,cu⟩
      · rcases lt_trichotomy j i with e|e|e
        · exact e
        · subst j;omega
        · have := (ht.2 i j e).1 ru.symm;omega
      · apply Fin.ext
        simp [sectionOf,ru,hr]
    choose f hf using ex
    have sub : (univ.image f) ⊆ univ.filter fun j =>
        j < i ∧ (sectionOf row col r h ∘ t) j = (sectionOf row col r h ∘ t) i := by
      intro j hj
      obtain ⟨c,_,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(hf c).1,(hf c).2.1⟩
    have inj : Function.Injective f := by
      intro c d eq
      apply Fin.ext
      rw [←(hf c).2.2,←(hf d).2.2,eq]
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
    exact le.trans (Nat.le_add_left ..)
  · have := h (t i);omega

lemma weighted_count (row col : I → ℕ) (h : ∀ i, row i < r ∨ col i < r)
    (full : ClosedLeft row col) (N l : ℕ) :
    (tableaux row col l).card * (∏ i, (N + col i)) ≤ (2*r*(N+r)).ascFactorial l := by
  let part := sectionOf row col r h
  have ord (s : Fin l → I) (hs : s ∈ tableaux row col l)
      (i j : Fin l) (lt : i < j) (eq : part (s i) = part (s j)) :
      row (s i)+col (s i) < row (s j)+col (s j) := by
    have same : row (s i) = row (s j) ∨ col (s i) = col (s j) := by
      have p := congrArg Fin.val eq
      unfold part sectionOf at p
      simp only at p
      split_ifs at p <;> omega
    have w := (mem_filter.mp hs).2.2 i j lt
    rcases same with k|k
    · have := w.1 k;omega
    · have := w.2 k;omega
  have inj : Set.InjOn (fun t : Fin l → I => part ∘ t) ↑(tableaux row col l) := by
    intro s hs t ht eq
    exact decode part (fun i => row i + col i) s t (mem_filter.mp hs).2.1.2
      (mem_filter.mp ht).2.1.2 (ord s hs) (ord t ht) eq
  calc
    _ = ∑ _t ∈ tableaux row col l, ∏ i, (N+col i) := by simp
    _ ≤ ∑ t ∈ tableaux row col l, wt (N+r) (part ∘ t) := by
      apply sum_le_sum
      intro t ht
      have std := (mem_filter.mp ht).2
      rw [← Fintype.prod_bijective t std.1 (fun i => N+col (t i)) (fun j => N+col j) (fun _ => rfl)]
      apply prod_le_prod (by intros;omega)
      intro i _
      have := encode_length row col h full t std i
      unfold part
      omega
    _ = ∑ u ∈ (tableaux row col l).image (fun t => part ∘ t), wt (N+r) u :=
      (sum_image inj).symm
    _ ≤ ∑ u : Fin l → Fin (2*r), wt (N+r) u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
    _ = _ := total ..

#print axioms weighted_count
end PriorCheck.Branch