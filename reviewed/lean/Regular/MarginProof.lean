import MarginLifts
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {W W' : V → V → ℤ}

/-- The distinguished value can move independently from the represented
    (n−1)-set, even when it coincides with one of its points. -/
def shift (p q : V ≃ V) (b : Present n V) : Present n V :=
  (p ∘ b.1, b.2.1, q b.2.2)

theorem shift_fibre {i : Fin n} {f g : Fin n → V} (p q : V ≃ V)
    (hp : ∀ u, u ≠ i → p (f u) = g u) (hq : q (f i) = g i)
    (b : Present n V)
    (hb : b ∈ (presentations n V).filter (fun a => forget i a = f)) :
    shift p q b ∈ (presentations n V).filter (fun a => forget i a = g) := by
  obtain ⟨ok,eq⟩ := mem_filter.mp hb
  have hi := mem_emb.mp (mem_product.mp ok).1
  refine mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_emb.mpr (p.injective.comp hi),mem_univ _⟩,?_⟩
  funext u
  by_cases h : u = i
  · subst u
    have e : b.2.2 = f i := by simpa [forget] using congrFun eq i
    simp only [forget,if_true,shift,e,hq]
  · have e : b.1 (b.2.1 u) = f u := by simpa [forget,h] using congrFun eq u
    simp only [forget,if_neg h,shift,Function.comp_apply,e,hp u h]

theorem same_repeats (i : Fin n) (f g : Fin n → V)
    (h : ∀ u v, u ≠ i → v ≠ i → (f u = f v ↔ g u = g v)) :
    presentationMultiplicity (presentations n V) (forget i) f =
      presentationMultiplicity (presentations n V) (forget i) g := by
  obtain ⟨p,hp⟩ := partial_perm i f g h
  let q := Equiv.swap (f i) (g i)
  have hq : q (f i) = g i := Equiv.swap_apply_left _ _
  have hp' (u : Fin n) (hu : u ≠ i) : p.symm (g u) = f u := by
    rw [← hp u hu,p.symm_apply_apply]
  have hq' : q.symm (g i) = f i := by rw [← hq,q.symm_apply_apply]
  refine card_bij' (fun b _ => shift p q b) (fun b _ => shift p.symm q.symm b)
    (shift_fibre p q hp hq) (shift_fibre p.symm q.symm hp' hq') ?_ ?_
  · intro b _
    simp [shift,Function.comp_def]
  · intro b _
    simp [shift,Function.comp_def]

omit [Fintype V] [DecidableEq V] in
lemma same_join (i : Fin n) (e e' : Fin (n-1) → V)
    (he : Function.Injective e) (he' : Function.Injective e')
    (pull : pullback W e = pullback W' e')
    (a : (Fin n → Fin (n-1)) × V) :
    sameExcept i W W' (forget i (e,a)) (forget i (e',a)) := by
  intro u v hu hv
  simp only [forget,if_neg hu,if_neg hv,he.eq_iff,he'.eq_iff,iff_self,true_and]
  exact congrFun (congrFun pull (a.1 u)) (a.1 v)

/-- Stronger than needed. No regularity or even symmetry of the matrices is
    required. Count each full assignment by embeddings of a containing
    (n−1)-set, and stratify by multiplicity to keep collisions exact. -/
theorem marginal_of_counts (lo : 2 ≤ n) (room : n-1 ≤ Fintype.card V)
    (counts : ∀ F : SignGraph (n-1), countType W F = countType W' F) :
    Marginal n W W' := by
  intro i X Y agree
  apply cancel_repeats (presentations n V) (forget i) (present_every lo room i) X Y
  intro k
  unfold presentations
  rw [sum_product,sum_product]
  refine agree_embeddings counts _ _ ?_
  intro e e' he he' pull
  refine sum_congr rfl ?_
  intro a _
  have same := same_join i e e' he he' pull a
  have mass := same_repeats i (forget i (e,a)) (forget i (e',a))
    (fun u v hu hv => (same u v hu hv).1)
  unfold presentations at mass
  rw [mass,agree _ _ same]

theorem marginal (lo : 4 ≤ n) (room : n ≤ Fintype.card V)
    (counts : ∀ F : SignGraph (n-1), countType W F = countType W' F) :
    Marginal n W W' :=
  marginal_of_counts (by omega) (by omega) counts

#print axioms same_repeats
#print axioms marginal_of_counts
#print axioms marginal
end SRGAudit.Plant.Nec
