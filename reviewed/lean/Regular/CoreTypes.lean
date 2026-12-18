import IntegralDirection
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {n : ℕ}
abbrev Pattern (n : ℕ) := Fin n → Fin n → ℕ
abbrev SignGraph (n : ℕ) := Fin n → Fin n → ℤ
def Simple (A : Pattern n) :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ (∀ i j, A i j < 2)

theorem Core.simple {A : Pattern n} (h : Core A) : Simple A := ⟨h.sym,h.diag,h.small⟩

theorem can_encode {A : Pattern n} (h : Simple A) :
    ∃ b, graphOf b = A := by
  refine ⟨fun p => decide (A p.1 p.2 = 1),?_⟩
  funext i j
  have hi := h.2.2 i j
  rcases lt_trichotomy i j with e|e|e
  · have t : A i j = 0 ∨ A i j = 1 := by omega
    rcases t with t|t <;> simp [graphOf,e,t]
  · subst j; simp [graphOf,h.2.1]
  · have t : A i j = 0 ∨ A i j = 1 := by omega
    rcases t with t|t <;> simp [graphOf,e,not_lt.mpr e.le,h.1 j i,t]

theorem orbit_mem {A B : Pattern n} (h : Simple A) :
    B ∈ copiesOf A ↔ (isos A B).Nonempty := by
  constructor
  · intro hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    have hi := mem_emb.mp he
    exact ⟨e,mem_isos.mpr ⟨hi,fun i j => (pull_parity A h.2.2 e hi i j).symm⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨hi,key⟩ := mem_isos.mp he
    refine mem_image.mpr ⟨e,mem_emb.mpr hi,?_⟩
    funext x y
    obtain ⟨u,rfl⟩ := Finite.surjective_of_injective hi x
    obtain ⟨v,rfl⟩ := Finite.surjective_of_injective hi y
    rw [pull_parity A h.2.2 e hi,key]

lemma isos_sym {A B : Pattern n} (h : (isos A B).Nonempty) : (isos B A).Nonempty := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hi,key⟩ := mem_isos.mp hf
  let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have ekey (i j : Fin n) : A i j = B (e i) (e j) := key i j
  refine ⟨e.symm,mem_isos.mpr ⟨e.symm.injective,?_⟩⟩
  intro i j
  rw [ekey]
  simp

lemma isos_trans {A B C : Pattern n} (h : (isos A B).Nonempty)
    (h' : (isos B C).Nonempty) : (isos A C).Nonempty := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  obtain ⟨fi,fe⟩ := mem_isos.mp hf
  obtain ⟨gi,ge⟩ := mem_isos.mp hg
  exact ⟨g ∘ f,mem_isos.mpr ⟨gi.comp fi,fun i j => (fe i j).trans (ge _ _)⟩⟩

theorem orbit_eq {A B : Pattern n} (h : Simple A) (h' : Simple B) :
    (isos A B).Nonempty ↔ copiesOf A = copiesOf B := by
  constructor
  · intro e
    ext D
    rw [orbit_mem h,orbit_mem h']
    exact ⟨isos_trans (isos_sym e),isos_trans e⟩
  · intro eq
    rw [← orbit_mem h,eq,orbit_mem h']
    exact ⟨id,mem_isos.mpr ⟨Function.injective_id,fun _ _ => rfl⟩⟩

/-- Exactly one index per connected unlabelled pattern of minimum degree three. -/
def types (n : ℕ) : Finset (Finset (Pattern n)) :=
  ((univ.image (@graphOf n)).filter Core).image copiesOf

theorem orbit_in {A : Pattern n} (h : Core A) : copiesOf A ∈ types n := by
  obtain ⟨b,eq⟩ := can_encode h.simple
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_univ _,eq⟩,h⟩,rfl⟩

theorem has_rep (i : ↥(types n)) : ∃ A, Core A ∧ copiesOf A = i.val := by
  obtain ⟨A,h,e⟩ := mem_image.mp i.property
  exact ⟨A,(mem_filter.mp h).2,e⟩

def rep (i : ↥(types n)) := (has_rep i).choose
theorem rep_core (i : ↥(types n)) : Core (rep i) := (has_rep i).choose_spec.1
theorem rep_eq (i : ↥(types n)) : copiesOf (rep i) = i.val := (has_rep i).choose_spec.2

theorem rep_distinct (i j : ↥(types n)) (h : (isos (rep i) (rep j)).Nonempty) : i = j := by
  apply Subtype.ext
  rw [← rep_eq i,← rep_eq j]
  exact (orbit_eq (rep_core i).simple (rep_core j).simple).mp h

theorem complete_axes [Nonempty (Fin n)] {m : ℕ}
    (big : threshold ((types n).card*n) n ≤ m) :
    ∃ W : List ↥(types n) → Points m → Points m → ℤ, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ k < n, ∀ F : SignGraph k, countType (W []) F = countType (W [j]) F) ∧
      (∀ i j, histogram upper (rep i) (W []) - histogram upper (rep i) (W [j]) =
         if i = j then 2 * ((2:ℤ)^m)^n else 0) ∧
      (∀ z : ↥(types n) → ℤ, (∀ i : ↥(types n), (∑ j, z j *
        (histogram upper (rep i) (W []) - histogram upper (rep i) (W [j]))) = 0) →
        ∀ j, z j = 0) := by
  exact axes rep rep_core rep_distinct (by rw [Fintype.card_coe];exact big)

#print axioms complete_axes
end SRGAudit.Plant
