import Values
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
variable {V : Type} [DecidableEq V] {S A B X Y : Finset V} {a b : V}
variable {G P Q : Rel V} {k : ℕ} {m : V → V} {ds us z : List ℕ} {f : ℕ → R}

lemma sidesLen (c : Cut G S A B a b k) (l : ds.length = (insert b A).card)
    (r : us.length = (insert a B).card) (t : z.length = S.card) :
    (ds ++ us ++ List.replicate (k-2) k).length = (z ++ ramp k).length := by
  obtain ⟨eq,sep,ha,hb,_,_,_,_,_,_,lo⟩ := c
  rw [card_insert_of_not_mem (fun i => sep b i hb)] at l
  rw [card_insert_of_not_mem (sep a ha)] at r
  rw [eq,card_union_of_disjoint (disjoint_left.mpr (fun i h => sep i h))] at t
  simp only [List.length_append,List.length_replicate,ramp_len]
  omega

lemma Run.fullLen (p : Run P S ∅ ds) : ds.length = S.card := by
  simpa only [card_empty,Nat.add_zero] using p.len

/-- Two-shore inequality for a single perfect elimination, with connected
    shores. This also applies to a chordal completion of a zip product. -/
theorem chordalGeneral (sy : Sym G) (cut : Cut G S A B a b k) (p : Run G S ∅ z) :
    ∃ u v, Run (fused G B b) (insert b A) ∅ u ∧ Run (fused G A a) (insert a B) ∅ v ∧
      ∀ g : ℕ → R, Monotone g → value g u + value g v + (k-2) • g k ≤
        value g z + value g (ramp k) := by
  obtain ⟨u,v,x,y,t⟩ := zipChordal sy cut p
  refine ⟨u,v,x,y,fun g h => ?_⟩
  have e := sidesLen cut x.fullLen y.fullLen p.fullLen
  have w := extendCost e (fun i j => by simpa only [cost_app,cost_rep] using t i j) g h
  simpa only [val_app,val_rep] using w

theorem lowerGeneral (sy : Sym G) (cut : Cut G S A B a b k) (p : Play G S z) :
    ∃ u v, Play (fused G B b) (insert b A) u ∧ Play (fused G A a) (insert a B) v ∧
      ∀ g : ℕ → R, Monotone g → value g u + value g v + (k-2) • g k ≤
        value g z + value g (ramp k) := by
  obtain ⟨u,v,x,y,t⟩ := zipPlay sy cut p
  refine ⟨u,v,x,y,fun g h => ?_⟩
  have e := sidesLen cut x.len y.len p.len
  have w := extendCost e (fun i j => by simpa only [cost_app,cost_rep] using t i j) g h
  simpa only [val_app,val_rep] using w

theorem composeGeneral (j : JoinData G A B X Y a b m k)
    (p : Ready (fused G B b) A X b) (q : Ready (fused G A a) B Y a)
    (u : Play (fused G B b) (insert b A) ds) (v : Play (fused G A a) (insert a B) us) :
    ∃ t, Play G (A ∪ B) t ∧ ∀ g : ℕ → R, Monotone g →
      value g t + value g (ramp k) ≤ value g ds + value g us + (k-2) • g k := by
  obtain ⟨t,r,h⟩ := zipCompose j p q u v
  refine ⟨t,r,fun g hg => ?_⟩
  have e := sidesLen j.cut u.len v.len r.len
  have w := extendCost e.symm (fun i l => by simpa only [cost_app,cost_rep] using h i l) g hg
  simpa only [val_app,val_rep] using w

/-- Exact scalar optimum for monotone costs in an ordered additive group.
    Original inputs only need optimal completions containing the port cliques. -/
theorem zipExactGeneral (j : JoinData G A B X Y a b m k)
    (p : Port (fused G B b) P A X b ds) (q : Port (fused G A a) Q B Y a us)
    (hf : Monotone f)
    (bp : ∀ u, Play (fused G B b) (insert b A) u → value f ds ≤ value f u)
    (bq : ∀ v, Play (fused G A a) (insert a B) v → value f us ≤ value f v) :
    ∃ t, Play G (A ∪ B) t ∧ (∀ x, Play G (A ∪ B) x → value f t ≤ value f x) ∧
      value f t + value f (ramp k) = value f ds + value f us + (k-2) • f k := by
  obtain ⟨t,r,w⟩ := upperOfPorts j p q
  have e := sidesLen j.cut p.run.fullLen q.run.fullLen r.len
  have h := extendCost e.symm (fun i l => by simpa only [cost_app,cost_rep] using w i l) f hf
  simp only [val_app,val_rep] at h
  have l : ∀ x, Play G (A ∪ B) x →
      value f ds + value f us + (k-2) • f k ≤ value f x + value f (ramp k) := by
    intro x hx
    obtain ⟨u,v,ru,rv,c⟩ := lowerGeneral (R:=R) j.symm j.cut hx
    exact le_trans (add_le_add_right (add_le_add (bp u ru) (bq v rv)) _) (c f hf)
  exact ⟨t,r,fun x hx => (add_le_add_iff_right _).mp (le_trans h (l x hx)),le_antisymm h (l t r)⟩

#print axioms chordalGeneral
#print axioms lowerGeneral
#print axioms composeGeneral
#print axioms zipExactGeneral
end Chol

