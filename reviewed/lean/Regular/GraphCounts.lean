import Histogram
open Finset Classical
noncomputable section
namespace SRGAudit.Bridge
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem labels_reindex (W : V → V → ℤ) (g : I → V) (gi : Function.Injective g) :
    labelSet I W (imageOf g) = (embeddings I I).image (pullback (pullback W g)) := by
  ext R
  simp only [labelSet,mem_image,mem_filter,mem_emb]
  constructor
  · rintro ⟨f,⟨fi,eq⟩,rfl⟩
    have cover (i : I) : ∃ j, g j = f i := by
      have t : f i ∈ imageOf g := eq ▸ (show f i ∈ imageOf f from mem_image_of_mem f (mem_univ i))
      simpa [imageOf] using t
    let e := fun i => (cover i).choose
    have ge : g ∘ e = f := funext fun i => (cover i).choose_spec
    refine ⟨e, Function.Injective.of_comp (ge.symm ▸ fi), ?_⟩
    rw [←ge];rfl
  · rintro ⟨e,ei,rfl⟩
    refine ⟨g ∘ e,⟨gi.comp ei,?_⟩,rfl⟩
    ext v
    simp only [imageOf,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨e i,hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j,rfl⟩ := Finite.surjective_of_injective ei i
      exact ⟨j,hi⟩

theorem key_iff (W W' : V → V → ℤ) (S T : Finset V)
    (hs : S ∈ subsets I V) (ht : T ∈ subsets I V) :
    key I W S = key I W' T ↔
    ∃ f g : I → V, Function.Injective f ∧ Function.Injective g ∧ imageOf f = S ∧
      imageOf g = T ∧ pullback W f = pullback W' g := by
  constructor
  · intro eq
    obtain ⟨f,fi,sf,kf⟩ := key_witness W S hs
    obtain ⟨g,gi,tg,kg⟩ := key_witness W' T ht
    exact ⟨f,g,fi,gi,sf,tg,kf.trans (eq.trans kg.symm)⟩
  · rintro ⟨f,g,fi,gi,rfl,rfl,e⟩
    rw [key,key,labels_reindex W f fi,labels_reindex W' g gi,e]

variable {X L M : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
  [AddCommGroup L]


theorem edge_histogram (w : Pairing L) (π : X → X ≃ L) (s : X → X → ℤ)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) :
    edgeSum O A (matrix w π s) = aut A * histogram O A (matrix w π s) := by
  let U := fun p q : X × L => s p.1 q.1 * w.χ p.2 (π p.1 q.1)
  have eq : matrix w π s = undirected U := by
    funext p q
    unfold matrix Pairing.host undirected U
    ring
  rw [edgeSum_eq w π s O orientation A sym loop,eq,
    ← signed_histogram U O orientation A sym loop small,signed,embeddings,sum_filter]
  let p := Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => L)
  symm
  let H := fun t : (I → X) × (I → L) => if separated t.1 t.2 then
    contribution A U (fun i => (t.1 i,t.2 i)) else 0
  calc
    _ = ∑ t, H t := by
      rw [← Equiv.sum_comp p H]
      refine sum_congr rfl ?_
      intro f _
      unfold H
      by_cases h : Function.Injective f
      · rw [if_pos h,if_pos (show separated (p f).1 (p f).2 from h)]
        rfl
      · rw [if_neg h,if_neg (show ¬separated (p f).1 (p f).2 from h)]
    _ = _ := by rw [Fintype.sum_prod_type];rfl

theorem switch_histogram (w : Pairing L) (π : X → X ≃ L)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2)
    (C : M → I → I → ℕ) (g : M → I → X)
    (gi : ∀ m, Function.Injective (g m)) (sc : ∀ m i j, C m i j < 2)
    (full : ∀ m i, ∃ j, C m i j = 1)
    (a b : M → X) (F : Family (fun x y => π x y) a b
      (fun i => parity (C i) (g i)) (Fintype.card I))
    (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup) :
    histogram O A (matrix w π (signs a b neg)) - histogram O A (matrix w π (signs a b pos)) =
    2 * (Fintype.card L : ℤ)^Fintype.card I *
      (isoBalance A C pos - isoBalance A C neg) := by
  apply mul_left_cancel₀ (show (aut A:ℤ) ≠ 0 by exact_mod_cast (aut_pos A).ne')
  rw [mul_sub, ←edge_histogram w π _ O orientation A sym loop small,
    ←edge_histogram w π _ O orientation A sym loop small,
    normalized_switch w π O orientation A sym loop small C g gi sc full a b F neg pos hn hp]
  ring

theorem smaller_histogram (w : Pairing L) (π : X → X ≃ L)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2)
    {T : M → X → X → ℕ} {k : ℕ} (a b : M → X)
    (F : Family (fun x y => π x y) a b T k) (lt : Fintype.card I < k)
    (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup) :
    histogram O A (matrix w π (signs a b neg)) = histogram O A (matrix w π (signs a b pos)) := by
  apply mul_left_cancel₀ (show (aut A:ℤ) ≠ 0 by exact_mod_cast (aut_pos A).ne')
  rw [←edge_histogram w π _ O orientation A sym loop small,
    ←edge_histogram w π _ O orientation A sym loop small]
  exact smaller_edges w π O orientation A sym loop small a b F lt neg pos hn hp

end SRGAudit.Bridge



