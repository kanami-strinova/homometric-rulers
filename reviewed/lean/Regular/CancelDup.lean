import Collision
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

omit [Fintype V] in
lemma agree_part (p : Dup n) (A : Pattern n) {f g : Fin n → V}
    (hs : sameExcept p.val.1 W W' f g) :
    part A W p (Function.update f p.val.1 (f p.val.2)) =
    part A W' p (Function.update g p.val.1 (g p.val.2)) := by
  let e := fun u => if u=p.val.1 then p.val.2 else u
  have ne (u) : e u ≠ p.val.1 := by
    dsimp [e];split
    · exact Ne.symm p.property
    · assumption
  have foo (a : Fin n → V) : Function.update a p.val.1 (a p.val.2) = a ∘ e := by
    funext i; by_cases h : i=p.val.1
    · subst i; simp [e]
    · simp [e,h]
  have h : repeats (f ∘ e) = repeats (g ∘ e) := by
    ext ⟨⟨u,v⟩,h⟩
    simpa only [repeats,mem_filter,mem_univ,true_and,Function.comp_apply] using
        (hs _ _ (ne u) (ne v)).1
  rw [foo,foo,part,part,h]
  split
  · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply,(hs _ _ (ne i) (ne j)).2]
  · rfl

lemma same_part [Nonempty V] (m : Marginal n W W') (A : Pattern n) (p : Dup n) :
    (∑ f, part A W p f) = ∑ g, part A W' p g := by
  apply mul_left_cancel₀ (show (Fintype.card V:ℤ) ≠ 0 by exact_mod_cast Fintype.card_pos.ne')
  rw [←switch_sum p.val.1,←switch_sum p.val.1]
  simp only [reduce_part]
  exact m p.val.1 _ _ (fun _ _ h => agree_part p A h)

theorem split_weight (A : Pattern n) (W : V → V → ℤ) :
    (∑ f, term A W f) = (∑ f ∈ embeddings (Fin n) V, term A W f) +
      ∑ p, ∑ f, part A W p f := by
  rw [embeddings,sum_filter,sum_comm (f:=fun p f => part A W p f),←sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Function.Injective f <;> simpa only [h,ite_true,ite_false] using parts A W f

theorem no_collisions [Nonempty V] (m : Marginal n W W') (A : Pattern n)
    (all : (∑ f, term A W f) = ∑ f, term A W' f) :
    (∑ f ∈ embeddings (Fin n) V, term A W f) =
      ∑ f ∈ embeddings (Fin n) V, term A W' f := by
  rw [split_weight,split_weight A W'] at all
  have e := sum_congr (s₁:=univ) rfl (fun p _ => same_part m A p)
  rw [e] at all
  exact add_right_cancel all

#print axioms no_collisions
end SRGAudit.Plant.Nec
