import MarginCounts
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge

section
variable {A B : Type} [DecidableEq A] [Fintype A]
def presentationMultiplicity (S : Finset B) (p : B → A) (x : A) :=
  (S.filter (fun b => p b = x)).card

lemma repeat_sum (S : Finset B) (p : B → A) (X : A → ℤ) (k : ℕ) :
    (∑ b ∈ S, if presentationMultiplicity S p (p b) = k then X (p b) else 0) =
    (k : ℤ) * ∑ a ∈ univ.filter (fun a => presentationMultiplicity S p a = k), X a := by
  have hm : ∀ b ∈ S, p b ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm,sum_filter,mul_sum]
  refine sum_congr rfl ?_
  intro a _
  calc
    _ = ∑ _b ∈ S.filter (fun b => p b = a), if presentationMultiplicity S p a = k then X a else 0 := by
      refine sum_congr rfl ?_
      intro b hb
      rw [(mem_filter.mp hb).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change (presentationMultiplicity S p a : ℤ) * _ = _
      split <;> simp_all

/-- A surjective presentation need not have constant fibre size. Restrict
    separately to each multiplicity and cancel there. -/
theorem cancel_repeats (S : Finset B) (p : B → A)
    (cover : ∀ x : A, ∃ b ∈ S, p b = x)
    (X Y : A → ℤ)
    (agree : ∀ k, (∑ b ∈ S, if presentationMultiplicity S p (p b) = k then X (p b) else 0) =
      ∑ b ∈ S, if presentationMultiplicity S p (p b) = k then Y (p b) else 0) :
    ∑ x, X x = ∑ y, Y y := by
  have hm : ∀ x ∈ univ, presentationMultiplicity S p x ∈ univ.image (presentationMultiplicity S p) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm X,← sum_fiberwise_of_maps_to hm Y]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  obtain ⟨b,hb,eq⟩ := cover x
  have ne : presentationMultiplicity S p x ≠ 0 := card_ne_zero.mpr ⟨b,mem_filter.mpr ⟨hb,eq⟩⟩
  have h := agree (presentationMultiplicity S p x)
  rw [repeat_sum,repeat_sum] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr ne) h
end

variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
abbrev Present (n : ℕ) (V : Type) :=
  (Fin (n-1) → V) × ((Fin n → Fin (n-1)) × V)
def presentations (n : ℕ) (V : Type) [Fintype V] : Finset (Present n V) :=
  embeddings (Fin (n-1)) V ×ˢ univ

def forget (i : Fin n) (b : Present n V) (u : Fin n) :=
  if u = i then b.2.2 else b.1 (b.2.1 u)

theorem present_every (lo : 2 ≤ n) (room : n-1 ≤ Fintype.card V) (i : Fin n) (f : Fin n → V) :
    ∃ b ∈ presentations n V, forget i b = f := by
  let R := (univ.erase i).image f
  have size : R.card ≤ n-1 := card_image_le.trans (by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin])
  obtain ⟨T,sub,sz⟩ := exists_superset_card_eq size room
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans sz)
  let g := fun u : Fin (n-1) => (e.symm u).val
  have gi : Function.Injective g := fun _ _ eq => e.symm.injective (Subtype.ext eq)
  have occ (j : Fin n) (hj : j ≠ i) : f j ∈ T :=
    sub (mem_image_of_mem _ (mem_erase.mpr ⟨hj,mem_univ _⟩))
  let u := fun j : Fin n => if h : j ≠ i then e ⟨f j,occ j h⟩ else ⟨0,by omega⟩
  refine ⟨(g,u,f i),mem_product.mpr ⟨mem_emb.mpr gi,mem_univ _⟩,?_⟩
  funext j
  by_cases h : j = i
  · simp [forget,h]
  · simp [forget,h,u,g]

omit [Fintype V] in
lemma partial_perm (i : Fin n) (f g : Fin n → V)
    (h : ∀ u v, u ≠ i → v ≠ i → (f u = f v ↔ g u = g v)) :
    ∃ p : V ≃ V, ∀ u, u ≠ i → p (f u) = g u := by
  let S := (univ.erase i).image f
  have existsAt (x : V) (hx : x ∈ S) : ∃ j, j ≠ i ∧ f j = x := by
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx
    exact ⟨j,(mem_erase.mp hj).1,eq⟩
  let r := fun x : V => if hx : x ∈ S then g (existsAt x hx).choose else x
  have re (j : Fin n) (hj : j ≠ i) : r (f j) = g j := by
    have mem : f j ∈ S := mem_image_of_mem _ (mem_erase.mpr ⟨hj,mem_univ _⟩)
    rw [show r (f j) = g (existsAt _ mem).choose from dif_pos mem]
    exact (h _ j (existsAt _ mem).choose_spec.1 hj).mp (existsAt _ mem).choose_spec.2
  have inj : Set.InjOn r (↑S) := by
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := existsAt x hx
    obtain ⟨b,hb,rfl⟩ := existsAt y hy
    rw [re a ha,re b hb] at eq
    exact (h a b ha hb).mpr eq
  obtain ⟨p,hp⟩ := extend_on (Equiv.refl V) S r inj
  refine ⟨p,?_⟩
  intro u hu
  exact (hp _ (mem_image_of_mem _ (mem_erase.mpr ⟨hu,mem_univ _⟩))).trans (re u hu)

#print axioms cancel_repeats
#print axioms present_every
#print axioms partial_perm
end SRGAudit.Plant.Nec
