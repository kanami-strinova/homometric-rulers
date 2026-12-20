import ShortTypes
import Walsh
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

abbrev X (m : ℕ) := Fin m → Bit
abbrev Slots (r k : ℕ) := Σ i : Index r k, Fin (orderOf i)
def bound (r k : ℕ) := threshold (Fintype.card (Slots r k)) k

structure Placement (r k m : ℕ) where
  H : Finset (X m)
  N : X m → Finset (X m)
  s : X m → X m ≃ X m
  g : ∀ i : Index r k, Fin (orderOf i) → X m
  ready : Prepared H N k s
  gi : ∀ i, Function.Injective (g i)
  inside : ∀ i x, g i x ∈ H
  cover : ∀ x ∈ H, ∃ i y, g i y = x
  row : ∀ i x, N (g i x) = (neigh (graph i) x).image (g i)

/-- Simultaneous placement, including disconnected types of differing orders. -/
theorem place (big : bound r k ≤ m) : Nonempty (Placement r k m) := by
  obtain ⟨width,large,rich⟩ := size_ok big
  rw [← order m] at large rich
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Slots r k) ≤ Fintype.card (X m) by unfold X; omega)
  let g := fun (i : Index r k) (x : Fin (orderOf i)) => e ⟨i,x⟩
  have hi (i : Index r k) : Function.Injective (g i) := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (e.injective h)).2
  let H := univ.image e
  have sz : H.card = Fintype.card (Slots r k) :=
    (card_image_of_injective _ e.injective).trans card_univ
  let G := fun p : Slots r k => (neigh (graph p.1) p.2).image (g p.1)
  let N := fun x : X m => if h : ∃ p, e p = x then G h.choose else ∅
  have row (i : Index r k) (x : Fin (orderOf i)) : N (g i x) = (neigh (graph i) x).image (g i) := by
    have h : ∃ p, e p = g i x := ⟨⟨i,x⟩,rfl⟩
    unfold N
    rw [dif_pos h,show h.choose = ⟨i,x⟩ from e.injective h.choose_spec]
  have empty (x : X m) (no : x ∉ H) : N x = ∅ := by
    have h : ¬∃ p, e p = x := by simpa [H] using no
    exact dif_neg h
  have inside (i : Index r k) (x : Fin (orderOf i)) : g i x ∈ H :=
    mem_image_of_mem _ (mem_univ _)
  have localgood (x : X m) : x ∉ N x ∧ N x ⊆ H ∧ (N x = ∅ ∨ 3 ≤ (N x).card) ∧
      (N x).card ≤ m+1 := by
    by_cases h : x ∈ H
    · obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp h
      change g i y ∉ N (g i y) ∧ N (g i y) ⊆ H ∧
          (N (g i y) = ∅ ∨ 3 ≤ (N (g i y)).card) ∧ (N (g i y)).card ≤ m+1
      rw [row,card_image_of_injective _ (hi i)]
      refine ⟨?_,image_subset_iff.mpr (fun z _ => inside i z),
        Or.inr (((good i).2 y).1),(card_le_univ _).trans ?_⟩
      · intro mem
        obtain ⟨z,hz,eq⟩ := mem_image.mp mem
        exact (in_neigh.mp hz).1 ((hi i eq).symm)
      · rw [Fintype.card_fin]; exact (weight_le i).trans width
    · simp [empty x h]
  rw [← sz] at large rich
  obtain ⟨s,ready⟩ := prepare (order m) (fun x => (localgood x).1) empty (fun x => (localgood x).2.1)
    (fun x => (localgood x).2.2.1) (fun x => (localgood x).2.2.2) large rich
  refine ⟨⟨H,N,s,g,ready,hi,inside,?_,row⟩⟩
  intro x hx
  obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp hx
  exact ⟨i,y,rfl⟩

variable (p : Placement r k m)
def label (x y : X m) := p.s x y

theorem planted_valid (i : Index r k) : Valid (graph i) (label p) (p.g i) := by
  intro x
  have h := (p.ready.zeros (p.g i x) _ (Subset.refl _)).mpr (Or.inr rfl)
  rw [p.row, sum_image (p.gi i).injOn] at h
  unfold localRow label
  rw [← sum_neigh (graph i) (good i).1.2.2 x (fun y => p.s (p.g i x) (p.g i y)) (p.ready.diag _)]
  exact h

/-- No active marked row can occur in a projected configuration of order at most r.
    Activity propagates along an entire planted connected component. -/
theorem no_hit (hr : r ≤ k) (hn : n ≤ r) {A : Pattern n} (sa : Simple A)
    (f : Fin n → X m) (ok : ∀ x, (∑ y, parity A f x y • label p x y) = 0)
    (x : X m) (hx : x ∈ p.H) (y : X m) (ne : x ≠ y) : parity A f x y ≠ 1 := by
  intro edge
  obtain ⟨i,a,rfl⟩ := p.cover x hx
  let U := fun z => (neigh (parity A f) (p.g i z)).Nonempty
  have size : (univ.image f).card ≤ n :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  have start : U a := ⟨y,in_neigh.mpr ⟨ne,edge⟩⟩
  have step : ∀ z t, U z → z ≠ t → graph i z t = 1 → U t := by
    intro z t hz hzt ht
    have row := forced p.ready (size.trans (hn.trans hr)) (parity_symm A sa.1 f)
      (fun _ _ => Nat.mod_lt _ (by decide)) (parity_zero A f) ok _ (p.inside i z) hz
    have h : p.g i t ∈ neigh (parity A f) (p.g i z) := by
      rw [row,p.row]
      exact mem_image_of_mem _ (in_neigh.mpr ⟨hzt,ht⟩)
    obtain ⟨h1,h2⟩ := in_neigh.mp h
    exact ⟨_,in_neigh.mpr ⟨h1.symm,(parity_symm A sa.1 f _ _).trans h2⟩⟩
  have sub : (univ.filter (reach (graph i) a)).image (p.g i) ⊆ univ.image f := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht⟩ := (mem_filter.mp hz).2 U start step
    by_contra bad
    have e := (in_neigh.mp ht).2
    rw [parity_zero _ _ _ _ bad] at e
    omega
  have hle := (card_le_card sub).trans (size.trans hn)
  rw [card_image_of_injective _ (p.gi i)] at hle
  exact (not_lt_of_ge hle) (((good i).2 a).2)

#print axioms no_hit
#print axioms place
#print axioms planted_valid
end SRGAudit.Plant.Short
