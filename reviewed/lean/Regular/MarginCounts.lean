import Marginals
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {W W' : V → V → ℤ}

/-- Equal multiplicities of every key suffice to compare totals whenever the
    summands agree across matching keys.  Empty classes need no representative. -/
theorem agree_classes {A B T : Type} [DecidableEq T]
    (S : Finset A) (U : Finset B) (l : A → T) (r : B → T)
    (counts : ∀ t, (S.filter (fun x => l x = t)).card =
      (U.filter (fun y => r y = t)).card)
    (X : A → ℤ) (Y : B → ℤ)
    (agree : ∀ x ∈ S, ∀ y ∈ U, l x = r y → X x = Y y) :
    ∑ x ∈ S, X x = ∑ y ∈ U, Y y := by
  let K := S.image l ∪ U.image r
  have hl : ∀ x ∈ S, l x ∈ K := fun _ hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hr : ∀ y ∈ U, r y ∈ K := fun _ hy => mem_union_right _ (mem_image_of_mem _ hy)
  rw [← sum_fiberwise_of_maps_to hl X,← sum_fiberwise_of_maps_to hr Y]
  refine sum_congr rfl ?_
  intro t _
  let L := S.filter (fun x => l x = t)
  let R := U.filter (fun y => r y = t)
  have eq : L.card = R.card := counts t
  have same (x : A) (hx : x ∈ L) (y : B) (hy : y ∈ R) : X x = Y y :=
    agree x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change ∑ x ∈ L, X x = ∑ y ∈ R, Y y
  by_cases zero : L.card = 0
  · simp [card_eq_zero.mp zero,card_eq_zero.mp (eq.symm.trans zero)]
  obtain ⟨a,ha⟩ := card_ne_zero.mp zero
  obtain ⟨b,hb⟩ := card_ne_zero.mp (show R.card ≠ 0 by rw [← eq];exact zero)
  calc
    _ = ∑ _ ∈ L, Y b := sum_congr rfl (fun x hx => same x hx b hb)
    _ = ∑ _ ∈ R, X a := by rw [sum_const,sum_const,eq,same a ha b hb]
    _ = _ := sum_congr rfl (fun y hy => same a ha y hy)

/-- Convert equality of unlabelled counts into equality of every
    cross-invariant function on labelled injections. -/
theorem agree_embeddings (counts : ∀ F : I → I → ℤ, countType W F = countType W' F)
    (X Y : (I → V) → ℤ)
    (agree : ∀ f g, Function.Injective f → Function.Injective g →
      pullback W f = pullback W' g → X f = Y g) :
    ∑ f ∈ embeddings I V, X f = ∑ g ∈ embeddings I V, Y g := by
  have hm : ∀ f ∈ embeddings I V, imageOf f ∈ subsets I V :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm X,← sum_fiberwise_of_maps_to hm Y]
  refine agree_classes _ _ (key I W) (key I W') counts _ _ ?_
  intro S hs T ht eq
  obtain ⟨f,g,fi,gi,rfl,rfl,same⟩ := (key_iff W W' S T hs ht).mp eq
  rw [← sum_labels f fi X,← sum_labels g gi Y]
  refine sum_congr rfl ?_
  intro e he
  exact agree _ _ (fi.comp (mem_emb.mp he)) (gi.comp (mem_emb.mp he))
    (congrArg (fun R => pullback R e) same)

#print axioms agree_classes
#print axioms agree_embeddings
end SRGAudit.Plant.Nec
