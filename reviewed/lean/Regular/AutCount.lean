import HostInjection
open Finset Classical
noncomputable section
namespace SRGAudit
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Endoinjections of a finite set are permutations. -/
def isos (A C : I → I → ℕ) : Finset (I → I) :=
  univ.filter (fun e => Function.Injective e ∧ ∀ i j, A i j = C (e i) (e j))

def aut (A : I → I → ℕ) := (isos A A).card

lemma mem_isos {A C : I → I → ℕ} {e : I → I} :
    e ∈ isos A C ↔ Function.Injective e ∧ ∀ i j, A i j = C (e i) (e j) := by
  simp [isos]

lemma aut_pos (A : I → I → ℕ) : 0 < aut A :=
  card_pos.mpr ⟨id, mem_isos.mpr ⟨Function.injective_id, fun _ _ => rfl⟩⟩

lemma iso_aut {A C : I → I → ℕ} (h : (isos A C).Nonempty) :
    (isos A C).card = aut A := by
  obtain ⟨e, he⟩ := h
  obtain ⟨ei, eq⟩ := mem_isos.mp he
  let p := Equiv.ofBijective e ⟨ei, Finite.surjective_of_injective ei⟩
  have key (i j : I) : A i j = C (p i) (p j) := eq i j
  symm
  apply card_bij (fun a _ => p ∘ a)
  · intro a ha
    obtain ⟨ai, ae⟩ := mem_isos.mp ha
    exact mem_isos.mpr ⟨p.injective.comp ai, fun i j => (ae i j).trans (key _ _)⟩
  · intro a _ b _ eq'
    exact funext fun i => p.injective (congrFun eq' i)
  · intro b hb
    obtain ⟨bi, be⟩ := mem_isos.mp hb
    refine ⟨p.symm ∘ b, mem_isos.mpr ⟨p.symm.injective.comp bi, ?_⟩, ?_⟩
    · intro i j
      simp only [Function.comp_apply]
      rw [key (p.symm (b i)) (p.symm (b j))]
      simp [be]
    · funext i
      simp

omit [DecidableEq I] [Fintype X] in
lemma push_iso {A C : I → I → ℕ} {g : I → X} {e : I → I}
    (ei : Function.Injective e) (eq : ∀ i j, A i j = C (e i) (e j)) :
    parity A (g ∘ e) = parity C g := by
  let p := Equiv.ofBijective e ⟨ei, Finite.surjective_of_injective ei⟩
  funext x y
  unfold parity push
  congr 1
  refine Fintype.sum_equiv p _ _ ?_
  intro i
  refine Fintype.sum_equiv p _ _ ?_
  intro j
  rw [eq]
  rfl

/- The support of the target uses every planted vertex. Thus every admissible
    injection lands on exactly this image, even for inputs with isolated vertices. -/
omit [Fintype X] [DecidableEq I] in
theorem exact_image {A C : I → I → ℕ} {g f : I → X}
    (gi : Function.Injective g) (fi : Function.Injective f)
    (smallC : ∀ i j, C i j < 2) (full : ∀ i, ∃ j, C i j = 1)
    (h : parity A f = parity C g) :
    univ.image g = univ.image f := by
  have sub : univ.image g ⊆ univ.image f := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj⟩ := full i
    by_contra h0
    have p := parity_zero A f (g i) (g j) h0
    rw [h, pull_parity C smallC g gi, hj] at p
    contradiction
  apply eq_of_subset_of_card_le sub
  rw [card_image_of_injective _ fi, card_image_of_injective _ gi]

theorem copies_isos {A C : I → I → ℕ} {g : I → X}
    (gi : Function.Injective g) (smallA : ∀ i j, A i j < 2)
    (smallC : ∀ i j, C i j < 2) (full : ∀ i, ∃ j, C i j = 1) :
    copies A (parity C g) = (isos A C).card := by
  symm
  unfold copies
  apply card_bij (fun e _ => g ∘ e)
  · intro e he
    obtain ⟨ei, eq⟩ := mem_isos.mp he
    exact mem_filter.mpr ⟨mem_univ _, gi.comp ei, push_iso ei eq⟩
  · intro e _ d _ h
    exact funext fun i => gi (congrFun h i)
  · intro f hf
    obtain ⟨_, fi, h⟩ := mem_filter.mp hf
    have same := exact_image gi fi smallC full h
    have has (i : I) : ∃ j, g j = f i := by
      have t : f i ∈ univ.image g := same.symm ▸ mem_image_of_mem f (mem_univ i)
      obtain ⟨j, _, hj⟩ := mem_image.mp t
      exact ⟨j,hj⟩
    let e := fun i => (has i).choose
    have ge (i : I) : g (e i) = f i := (has i).choose_spec
    have ei : Function.Injective e := by
      intro i j eq
      exact fi ((ge i).symm.trans ((congrArg g eq).trans (ge j)))
    refine ⟨e, mem_isos.mpr ⟨ei, ?_⟩, funext ge⟩
    intro i j
    rw [← pull_parity A smallA f fi, h, ← ge, ← ge, pull_parity C smallC g gi]

theorem copies_aut {A C : I → I → ℕ} {g : I → X}
    (gi : Function.Injective g) (smallA : ∀ i j, A i j < 2)
    (smallC : ∀ i j, C i j < 2) (full : ∀ i, ∃ j, C i j = 1) :
    copies A (parity C g) = if (isos A C).Nonempty then aut A else 0 := by
  rw [copies_isos gi smallA smallC full]
  split
  · next h => exact iso_aut h
  · next h => simpa using not_nonempty_iff_eq_empty.mp h

end SRGAudit

