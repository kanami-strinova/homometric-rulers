import PrefixClasses
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable [Fintype I] [DecidableEq I]
abbrev Rep (S : Finset I) (n : ℕ) (V : Type) :=
  (Fin n → V) × ((↥S → Fin n) × (I → V))
def chart (S : Finset I) (n : ℕ) (V : Type) [Fintype V] : Finset (Rep S n V) :=
  embeddings (Fin n) V ×ˢ univ
def val (S : Finset I) (n : ℕ) (y : Rep S n V) (u : I) :=
  if h : u ∈ S then y.1 (y.2.1 ⟨u,h⟩) else y.2.2 u


theorem covers (S : Finset I) (hn : S.card ≤ n) (room : n ≤ Fintype.card V)
    (f : I → V) : ∃ b ∈ chart S n V, val S n b = f := by
  obtain ⟨T,sub,sz⟩ := exists_superset_card_eq
    (show (S.image f).card ≤ n from card_image_le.trans hn) room
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans sz)
  let g := fun i => (e.symm i).val
  have gi : Function.Injective g := fun _ _ eq => e.symm.injective (Subtype.ext eq)
  let index := fun u : ↥S => e ⟨f u,sub (mem_image_of_mem _ u.property)⟩
  exact ⟨(g,index,f),mem_product.mpr ⟨mem_emb.mpr gi,mem_univ _⟩,by
    funext x;by_cases h : x ∈ S <;> simp [val,h,g,index]⟩

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem extension (S : Finset I) (f g : I → V)
    (h : ∀ u ∈ S, ∀ v ∈ S, (f u = f v ↔ g u = g v)) :
    ∃ p : V ≃ V, ∀ u ∈ S, p (f u) = g u := by
  have wit (x : V) (hx : x ∈ S.image f) : ∃ j ∈ S, f j = x := mem_image.mp hx
  let r := fun x : V => if t : x ∈ S.image f then g (wit x t).choose else x
  have re (j : I) (hj : j ∈ S) : r (f j) = g j := by
    have hm := mem_image_of_mem f hj
    unfold r
    rw [dif_pos hm]
    exact (h _ (wit _ hm).choose_spec.1 j hj).mp (wit _ hm).choose_spec.2
  have inj : Set.InjOn r (↑(S.image f)) := by
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [re a ha,re b hb] at eq
    exact (h a ha b hb).mpr eq
  obtain ⟨p,hp⟩ := extend_on (Equiv.refl V) (S.image f) r inj
  exact ⟨p,fun u hu => (hp _ (mem_image_of_mem _ hu)).trans (re u hu)⟩

variable {S : Finset I}
def changeLabel (p : V ≃ V) (q : I → V ≃ V) (b : Rep S n V) : Rep S n V :=
  (p ∘ b.1,b.2.1,fun i => q i (b.2.2 i))

lemma move_chart (p : V ≃ V) (q : I → V ≃ V) {f g : I → V}
    (h : ∀ u ∈ S, p (f u) = g u) (hq : ∀ u, q u (f u) = g u) (b : Rep S n V)
    (hb : b ∈ (chart S n V).filter (fun a => val S n a = f)) :
    changeLabel p q b ∈ (chart S n V).filter (fun a => val S n a = g) := by
  obtain ⟨ok,eq⟩ := mem_filter.mp hb
  have hi := mem_emb.mp (mem_product.mp ok).1
  refine mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_emb.mpr (p.injective.comp hi),mem_univ _⟩,?_⟩
  funext u
  have e := congrFun eq u
  by_cases hu : u ∈ S
  · simp only [val,dif_pos hu] at e
    simp only [val,dif_pos hu,changeLabel,Function.comp_apply,e,h u hu]
  · simp only [val,dif_neg hu] at e
    simp only [val,dif_neg hu,changeLabel,e,hq u]

lemma mult_same (n : ℕ) (f g : I → V)
    (h : ∀ u ∈ S, ∀ v ∈ S, (f u = f v ↔ g u = g v)) :
    presentationMultiplicity (chart S n V) (val S n) f =
      presentationMultiplicity (chart S n V) (val S n) g := by
  obtain ⟨p,hp⟩ := extension S f g h
  let q := fun u => Equiv.swap (f u) (g u)
  have hq (u) : q u (f u) = g u := Equiv.swap_apply_left _ _
  have hp' (u) (hu : u ∈ S) : p.symm (g u) = f u := by rw [← hp u hu,p.symm_apply_apply]
  have hq' (u) : (q u).symm (g u) = f u := by rw [← hq u,(q u).symm_apply_apply]
  refine card_bij' (fun b _ => changeLabel p q b)
    (fun b _ => changeLabel p.symm (fun u => (q u).symm) b)
    (move_chart p q hp hq) (move_chart p.symm _ hp' hq') ?_ ?_
  · intro b _; simp [changeLabel,Function.comp_def]
  · intro b _; simp [changeLabel,Function.comp_def]

#print axioms covers
#print axioms mult_same
end SRGAudit.Plant.Prefix
