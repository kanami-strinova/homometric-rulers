import Bridge
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T A B X Y : Finset V} {a b z : V}
variable {G H P Q : Rel V} {ds us : List ℕ} {k : ℕ}

structure Matching (G : Rel V) (A B X Y : Finset V) (m : V → V) : Prop where
  sep : ∀ i ∈ A, i ∉ B
  left : X ⊆ A
  right : Y ⊆ B
  inj : Set.InjOn m ↑X
  target : ∀ i ∈ X, m i ∈ Y
  cross : ∀ i ∈ A, ∀ j ∈ B, G i j → i ∈ X ∧ m i = j

lemma assembled (sy : Sym G) {m : V → V} (mt : Matching G A B X Y m)
    (p : Run P A X ds) (q : Run Q B Y us) (u : Sub G P A) (v : Sub G Q B) :
    Bound G (A ∪ B) (ds ++ (us ++ (List.replicate X.card Y.card ++ ramp Y.card))) := by
  apply peel p sy u mt.sep (fun i h j g e => (mt.cross i h j g e).1)
  intro H sh sub c
  rw [union_comm]
  apply peel q sh (fun _ i _ j n e => v i j n (sub i j n e))
    (fun i hi g => mt.sep i (mt.left g) hi)
  · intro i hi j hj e
    obtain ⟨h,t⟩ := mt.cross j (mt.left hj) i hi (c _ hj _ hi (sh e))
    exact t ▸ mt.target j h
  intro J sj _ d
  rw [union_comm]
  apply bridge m mt.inj mt.target (fun i hi h => mt.sep i (mt.left hi) (mt.right h))
  intro i hi j hj n e
  have l := mt.target j hj
  have g := c i hi _ (mt.right l) (sh (d _ l i hi (sj e)))
  exact n (mt.inj hi hj (mt.cross i (mt.left hi) _ (mt.right l) g).2)

lemma portPrefix (rp : Run P (insert b A) ∅ ds) (sp : Sym P) (cl : Clique P (insert b X))
    (s : X ⊆ A) (no : b ∉ A) :
    ∃ u, Run P A X u ∧ ∀ f, Inc f →
     cost f u + (f X.card + cost f (ramp X.card)) ≤ cost f ds := by
  obtain ⟨t,r,c⟩ := root rp sp cl (insert_subset_insert b s)
  obtain ⟨u,p,l⟩ := r.trim (mem_insert_self b X)
  have h : b ∉ X := fun t => no (s t)
  rw [erase_insert no,erase_insert h] at p
  refine ⟨u,p,fun f hf => ?_⟩
  rw [c,card_insert_of_not_mem h,ramp_succ,cost_cons]
  exact Nat.add_le_add_right (l f hf) _

lemma cost_rep (f : ℕ → ℕ) (n d : ℕ) :
    cost f (List.replicate n d) = n * f d := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,cost_cons,ih,Nat.succ_mul,Nat.add_comm]

/-- An upper bound using two specified completions whose port neighborhoods
    contain the required cliques. Extra port edges need not be ruled out. -/
theorem zipUpper (sy : Sym G) {m : V → V} (mt : Matching G A B X Y m)
    (ha : a ∈ A) (hb : b ∈ B) (cx : X.card = k) (cy : Y.card = k) (lo : 2 ≤ k)
    (sp : Sym P) (sq : Sym Q) (u : Sub G P A) (v : Sub G Q B)
    (cp : Clique P (insert b X)) (cq : Clique Q (insert a Y))
    (rp : Run P (insert b A) ∅ ds) (rq : Run Q (insert a B) ∅ us) :
    ∃ z, Play G (A ∪ B) z ∧ ∀ f, Inc f →
      cost f z + cost f (ramp k) ≤ cost f ds + cost f us + (k-2)*f k := by
  obtain ⟨_,p,l⟩ := portPrefix rp sp cp mt.left (fun i => mt.sep b i hb)
  obtain ⟨_,q,r⟩ := portPrefix rq sq cq mt.right (mt.sep a ha)
  obtain ⟨z,run,ub⟩ := assembled sy mt p q u v
  refine ⟨z,run,fun f hf => ?_⟩
  have x := l f hf
  have y := r f hf
  have w := ub f hf
  rw [cx] at x
  rw [cy] at y
  rw [cost_app,cost_app,cost_app,cost_rep,cx,cy] at w
  have t := congrArg (fun n => n * f k) (show (k-2)+2 = k by omega)
  simp only [Nat.add_mul,Nat.two_mul] at t
  omega

#print axioms zipUpper
end Chol

