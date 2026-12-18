import Core
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T : Finset V} {x y : V} {E H : Rel V}
variable {ds : List ℕ}

def elim (E : Rel V) (x : V) : Rel V := fun i j => E i j ∨ E x i ∧ E x j

omit [DecidableEq V] in
lemma symElim (s : Sym E) : Sym (elim E x) := by
  intro i j e
  exact e.elim (fun a => .inl (s a)) (fun a => .inr a.symm)

/-- Actual elimination adds all missing edges in the open neighborhood. -/
inductive Play : Rel V → Finset V → List ℕ → Prop
  | nil (E) : Play E ∅ []
  | step {E S x ds} (hx : x ∈ S) (tail : Play (elim E x) (S.erase x) ds) :
      Play E S ((nb E S x).card :: ds)

def Sub (E H : Rel V) (S : Finset V) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b → E a b → H a b

omit [DecidableEq V] in
lemma Sub.small (e : Sub E H S) (t : T ⊆ S) : Sub E H T :=
  fun _ a _ b => e (t a) (t b)

lemma nb_subgraph (e : Sub E H S) (hx : x ∈ S) : nb E S x ⊆ nb H S x := by
  intro i hi
  obtain ⟨n,m,t⟩ := mem_nb.mp hi
  exact mem_nb.mpr ⟨n,m,e hx m n.symm t⟩

lemma Run.transfer (r : Run E S T ds) (p : Sub E H S) (q : Sub H E S) :
    Run H S T ds := by
  induction r with
  | stop => exact .stop _
  | @step U W z as hz hc hr ih =>
    have eq := Subset.antisymm (nb_subgraph p hz) (nb_subgraph q hz)
    rw [eq]
    refine .step hz ?_ (ih (p.small (erase_subset ..)) (q.small (erase_subset ..)))
    rw [← eq]
    exact fun _ a _ b n => p (mem_nb.mp a).2.1 (mem_nb.mp b).2.1 n (hc a b n)

/-- Every real order gives a chordal completion with exactly that trace. -/
lemma Play.complete (r : Play E S ds) (s : Sym E) :
    ∃ H, Sym H ∧ Sub E H S ∧ Run H S ∅ ds := by
  induction r with
  | nil E => exact ⟨E,s,fun _ _ _ _ _ a => a,.stop _⟩
  | @step G U z as hz _ ih =>
    obtain ⟨J,sj,t,r⟩ := ih (symElim s)
    let K : Rel V := fun a b => if a = z ∨ b = z then G a b else J a b
    have sy : Sym K := by
      intro a b e
      change (if a = z ∨ b = z then G a b else J a b) at e
      unfold K
      by_cases h : a = z ∨ b = z
      · rw [if_pos h] at e
        rw [if_pos h.symm]
        exact s e
      · rw [if_neg h] at e
        rw [if_neg (fun u => h u.symm)]
        exact sj e
    have up : Sub G K U := by
      intro a ha b hb n e
      unfold K
      split
      · exact e
      · rename_i h
        exact t (mem_erase.mpr ⟨fun u => h (.inl u),ha⟩)
                (mem_erase.mpr ⟨fun u => h (.inr u),hb⟩) n (.inl e)
    have eq : nb G U z = nb K U z := by ext; simp [K]
    refine ⟨K,sy,up,?_⟩
    rw [eq]
    apply Run.step hz
    · rw [← eq]
      intro a ha b hb n
      obtain ⟨u,m,l⟩ := mem_nb.mp ha
      obtain ⟨v,k,j⟩ := mem_nb.mp hb
      simp only [K,u,v,or_self,if_false]
      exact t (mem_erase.mpr ⟨u,m⟩) (mem_erase.mpr ⟨v,k⟩) n (.inr ⟨l,j⟩)
    · apply r.transfer <;> intro a ha b hb n <;>
        simp [K,(mem_erase.mp ha).1,(mem_erase.mp hb).1]

/-- An order on a chordal supergraph works on the input at no greater cost
    for every increasing cost, with a single choice of order. -/
lemma Run.realize (r : Run H S ∅ ds) (p : Sub E H S) :
    ∃ a, Play E S a ∧ ∀ f, Inc f → cost f a ≤ cost f ds := by
  generalize hT : (∅ : Finset V) = T at r
  induction r generalizing E with
  | stop W => subst W; exact ⟨[],.nil _,fun _ _ => le_rfl⟩
  | @step U W z as hz hc hr ih =>
    have e : Sub (elim E z) H (U.erase z) := by
      intro a ha b hb n h
      obtain ⟨u,m⟩ := mem_erase.mp ha
      obtain ⟨v,l⟩ := mem_erase.mp hb
      rcases h with h|⟨h,g⟩
      · exact p m l n h
      · exact hc (mem_nb.mpr ⟨u,m,p hz m u.symm h⟩)
                 (mem_nb.mpr ⟨v,l,p hz l v.symm g⟩) n
    obtain ⟨a,h,c⟩ := ih e hT
    exact ⟨_,.step hz h,fun f hf =>
      Nat.add_le_add (hf (card_le_card (nb_subgraph p hz))) (c f hf)⟩
end Chol

