import Connectivity
import Safe
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {A B X Y : Finset V} {a b : V}
variable {G P Q : Rel V} {k : ℕ} {m : V → V} {ds us : List ℕ} {f : ℕ → ℕ}

/-- A lower bound on all realizable traces. Used with a realizable trace
    or one from a completion, in which case Run.realize gives attainability. -/
def Best (f : ℕ → ℕ) (G : Rel V) (S : Finset V) (ds : List ℕ) :=
  ∀ t, Play G S t → cost f ds ≤ cost f t

/-- The following data encode the zip product, with port vertices renamed.
    The endpoints a,b are any one matched pair. -/
structure JoinData (G : Rel V) (A B X Y : Finset V) (a b : V) (m : V → V) (k : ℕ) : Prop where
  symm : Sym G
  mt : Matching G A B X Y m
  edges : ∀ i ∈ X, G i (m i)
  ha : a ∈ A
  hb : b ∈ B
  edge : G a b
  cx : X.card = k
  cy : Y.card = k
  lo : 2 ≤ k
  kp : KConn (fused G B b) (insert b A) k
  kq : KConn (fused G A a) (insert a B) k

lemma JoinData.cut (j : JoinData G A B X Y a b m k) : Cut G (A ∪ B) A B a b k :=
  zipCut j.symm j.mt j.edges j.ha j.hb j.edge j.cx j.cy j.lo j.kp j.kq

structure Port (E P : Rel V) (A X : Finset V) (b : V) (ds : List ℕ) : Prop where
  symm : Sym P
  more : Sub E P (insert b A)
  tail : Clique P (insert b X)
  run : Run P (insert b A) ∅ ds

theorem upperOfPorts (j : JoinData G A B X Y a b m k)
    (p : Port (fused G B b) P A X b ds) (q : Port (fused G A a) Q B Y a us) :
    ∃ z, Play G (A ∪ B) z ∧ ∀ f, Inc f →
      cost f z + cost f (ramp k) ≤ cost f ds + cost f us + (k-2)*f k :=
  zipUpper j.symm j.mt j.ha j.hb j.cx j.cy j.lo p.symm q.symm
    (fun _ i _ l n e => p.more (mem_insert_of_mem i) (mem_insert_of_mem l) n (.inl e))
    (fun _ i _ l n e => q.more (mem_insert_of_mem i) (mem_insert_of_mem l) n (.inl e))
    p.tail q.tail p.run q.run

/-- Exact optimum for the zip product when each input admits an optimal
    completion making its original port neighborhood a clique. -/
theorem zipExact (j : JoinData G A B X Y a b m k)
    (p : Port (fused G B b) P A X b ds) (q : Port (fused G A a) Q B Y a us)
    (hf : Inc f) (bp : Best f (fused G B b) (insert b A) ds)
    (bq : Best f (fused G A a) (insert a B) us) :
    ∃ z, Play G (A ∪ B) z ∧ Best f G (A ∪ B) z ∧
      cost f z + cost f (ramp k) = cost f ds + cost f us + (k-2)*f k := by
  obtain ⟨z,r,w⟩ := upperOfPorts j p q
  have l : ∀ t, Play G (A ∪ B) t →
      cost f ds + cost f us + (k-2)*f k ≤ cost f t + cost f (ramp k) := by
    intro t ht
    obtain ⟨u,v,ru,rv,e⟩ := zipPlay j.symm j.cut ht
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add (bp u ru) (bq v rv)) _) (e f hf)
  have eq := le_antisymm (w f hf) (l z r)
  exact ⟨z,r,fun t ht => Nat.le_of_add_le_add_right (le_trans eq.le (l t ht)),eq⟩

/-- A sufficient hypothesis for min-plus composition of full Pareto fronts.
    The same completion must dominate a given trace for all increasing costs. -/
def Ready (E : Rel V) (A X : Finset V) (b : V) : Prop :=
  ∀ t, Play E (insert b A) t → ∃ P d, Port E P A X b d ∧ ∀ f, Inc f → cost f d ≤ cost f t

/-- One direction of simultaneous cost domination. The reverse for each z
    follows from zipPlay j.symm j.cut, without Ready. -/
theorem zipCompose (j : JoinData G A B X Y a b m k)
    (p : Ready (fused G B b) A X b) (q : Ready (fused G A a) B Y a)
    (u : Play (fused G B b) (insert b A) ds) (v : Play (fused G A a) (insert a B) us) :
    ∃ z, Play G (A ∪ B) z ∧ ∀ f, Inc f →
      cost f z + cost f (ramp k) ≤ cost f ds + cost f us + (k-2)*f k := by
  obtain ⟨_,_,hp,l⟩ := p ds u
  obtain ⟨_,_,hq,r⟩ := q us v
  obtain ⟨_,g,w⟩ := upperOfPorts j hp hq
  exact ⟨_,g,fun f hf =>
    le_trans (w f hf) (Nat.add_le_add_right (Nat.add_le_add (l f hf) (r f hf)) _)⟩

#print axioms safeFan
#print axioms zipPlay
#print axioms zipExact
#print axioms zipCompose
end Chol

