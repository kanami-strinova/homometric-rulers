import PlantLocks
import Directions
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
variable {I M X : Type} [Fintype I] [DecidableEq I] [Fintype M]
  [DecidableEq X] [Fintype X] {m : ℕ}

/-- Connected, simple and of minimum degree at least three. -/
structure Core (A : I → I → ℕ) : Prop where
  sym : ∀ x y, A x y = A y x
  small : ∀ x y, A x y < 2
  diag : ∀ x, A x x = 0
  conn : ∀ x y, reach A x y
  degree : ∀ x, 3 ≤ (neigh A x).card

theorem Core.full {A : I → I → ℕ} (c : Core A) (x : I) : ∃ y, A x y = 1 := by
  obtain ⟨y,h⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (c.degree x))
  exact ⟨y,(in_neigh.mp h).2⟩

theorem map_neigh {A : I → I → ℕ} (c : Core A) {g : I → X} (hi : Function.Injective g)
    (x : I) : neigh (parity A g) (g x) = (neigh A x).image g := by
  ext y
  rw [in_neigh]
  constructor
  · rintro ⟨ne,e⟩
    have hy : y ∈ univ.image g := by
      by_contra h
      rw [parity_symm A c.sym,parity_zero A g _ _ h] at e
      omega
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    rw [pull_parity A c.small g hi] at e
    exact mem_image.mpr ⟨z,in_neigh.mpr ⟨fun h => ne (congrArg g h),e⟩,rfl⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [pull_parity A c.small g hi]
    exact ⟨hi.ne (in_neigh.mp hz).1,(in_neigh.mp hz).2⟩

theorem push_block {A : I → I → ℕ} (c : Core A) {g : I → X} (hi : Function.Injective g)
    {H : Finset X} {N : X → Finset X}
    (inside : ∀ x, g x ∈ H)
    (row : ∀ x, N (g x) = (neigh A x).image g)
    {u v : I} (mark : A u v = 1) :
    Block H N (Fintype.card I) (parity A g) (univ.image g) (g u) (g v) := by
  refine ⟨image_subset_iff.mpr (fun i _ => inside i),
    (card_image_of_injective _ hi).trans card_univ,parity_symm _ c.sym g,
    fun _ _ => Nat.mod_lt _ (by decide),?_,parity_zero A g,?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ univ.image g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [pull_parity A c.small g hi,c.diag]
    · exact parity_zero A g _ _ h
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [map_neigh c hi,row]
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    intro U start step
    refine c.conn u i (fun j => U (g j)) start ?_
    intro j l hj ne e
    exact step _ _ hj (hi.ne ne) ((pull_parity A c.small g hi j l).trans e)
  · rw [pull_parity A c.small g hi,mark]

def enough (h k q : ℕ) := 2*(h+k) ≤ q ∧ h*(k+1)*cost h k < q

/-- Fixed finitely many prescribed copies. The sufficient bound depends on the
    total number of planted vertices. No local lemma or oracle is needed. -/
theorem planted [Nonempty I] (C : M → I → I → ℕ) (core : ∀ i, Core (C i))
    (card : Fintype.card X = 2^m)
    (width : Fintype.card I ≤ m+1)
    (q : enough (Fintype.card (M × I)) (Fintype.card I) (Fintype.card X)) :
    ∃ (s : X → X ≃ (Fin m → Bit)) (g : M → I → X) (a b : M → X),
      (∀ x, s x x = 0) ∧ (∀ i, Function.Injective (g i)) ∧
      Family (fun x y => s x y) a b (fun i => parity (C i) (g i)) (Fintype.card I) := by
  obtain ⟨large,rich⟩ := q
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (M × I) ≤ Fintype.card X by omega)
  let g := fun (i : M) (x : I) => e (i,x)
  have hi (i : M) : Function.Injective (g i) := fun _ _ h => (Prod.mk.inj (e.injective h)).2
  let H := univ.image e
  have sz : H.card = Fintype.card (M × I) :=
    (card_image_of_injective _ e.injective).trans card_univ
  let G := fun p : M × I => (neigh (C p.1) p.2).image (g p.1)
  let N := fun x : X => if h : ∃ p, e p = x then G h.choose else ∅
  have row (i : M) (x : I) : N (g i x) = (neigh (C i) x).image (g i) := by
    have h : ∃ p, e p = g i x := ⟨(i,x),rfl⟩
    unfold N
    rw [dif_pos h,show h.choose = (i,x) from e.injective h.choose_spec]
  have empty (x : X) (no : x ∉ H) : N x = ∅ := by
    have h : ¬∃ p, e p = x := by simpa [H] using no
    exact dif_neg h
  have inside (i : M) (x : I) : g i x ∈ H := mem_image_of_mem _ (mem_univ _)
  have good (x : X) : x ∉ N x ∧ N x ⊆ H ∧ (N x = ∅ ∨ 3 ≤ (N x).card) ∧
      (N x).card ≤ m+1 := by
    by_cases h : x ∈ H
    · obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp h
      change g i y ∉ N (g i y) ∧ N (g i y) ⊆ H ∧
          (N (g i y) = ∅ ∨ 3 ≤ (N (g i y)).card) ∧ (N (g i y)).card ≤ m+1
      rw [row,card_image_of_injective _ (hi i)]
      refine ⟨?_,image_subset_iff.mpr (fun z _ => inside i z),
        Or.inr ((core i).degree y),(card_le_univ _).trans width⟩
      intro mem
      obtain ⟨z,hz,eq⟩ := mem_image.mp mem
      exact (in_neigh.mp hz).1 ((hi i eq).symm)
    · simp [empty x h]
  rw [← sz] at large rich
  obtain ⟨s,ready⟩ := prepare card (fun x => (good x).1) empty (fun x => (good x).2.1)
    (fun x => (good x).2.2.1) (fun x => (good x).2.2.2) large rich
  let u : I := Classical.arbitrary _
  choose v hv using fun i => (core i).full u
  refine ⟨s,g,fun i => g i u,fun i => g i (v i),ready.diag,hi,
    assemble ready (fun i => univ.image (g i)) _ _ _
      (fun i => push_block (core i) (hi i) (inside i) (row i) (hv i)) ?_⟩
  intro i j ne h
  obtain ⟨x,_,eq⟩ := mem_image.mp h
  exact ne (Prod.mk.inj (e.injective eq)).1

#print axioms planted
end SRGAudit.Plant
