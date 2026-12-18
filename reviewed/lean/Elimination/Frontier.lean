import Optimal
open Finset
open scoped Classical
noncomputable section
namespace Chol.Pareto
variable {V : Type} [DecidableEq V] {S A B X Y : Finset V} {a b : V}
variable {G : Rel V} {m : V → V} {k n : ℕ}

def edges (d : ℕ) := d
def flops (d : ℕ) := (1+d)^2
lemma e_inc : Inc edges := fun _ _ h => h
lemma f_inc : Inc flops := fun _ _ h => Nat.pow_le_pow_left (Nat.add_le_add_left h 1) _

def Point (n t : ℕ) (z : List ℕ) : Prop :=
  cost edges z = 104*n + t ∧ cost flops z + 17*t + 2 = 761*n

def Frontier (G : Rel V) (S : Finset V) (n : ℕ) : Prop :=
  (∀ z, Play G S z → ∃ t ≤ n, 104*n+t ≤ cost edges z ∧ 761*n ≤ cost flops z + 17*t + 2) ∧
  (∀ t ≤ n, ∃ z, Play G S z ∧ Point n t z)

/-- Exactly the two base outcomes and three scalar lower bounds needed
from an optimality certificate for one leaf. -/
def Base (G : Rel V) (S : Finset V) : Prop :=
  (∀ z, Play G S z → 104 ≤ cost edges z ∧ 742 ≤ cost flops z ∧
    (cost edges z = 104 → 759 ≤ cost flops z)) ∧
  (∃ u, Play G S u ∧ cost edges u = 104 ∧ cost flops u = 759) ∧
  (∃ v, Play G S v ∧ cost edges v = 105 ∧ cost flops v = 742)

theorem base (h : Base G S) : Frontier G S 1 := by
  obtain ⟨lo,⟨u,hu,ue,uf⟩,⟨v,hv,ve,vf⟩⟩ := h
  constructor
  · intro z hz
    obtain ⟨e,f,g⟩ := lo z hz
    by_cases eq : cost edges z = 104
    · exact ⟨0,by decide,by omega,by omega⟩
    · exact ⟨1,by decide,by omega,by omega⟩
  intro t ht
  rcases Nat.eq_zero_or_pos t with eq|pos
  · exact ⟨u,hu,by unfold Point; omega⟩
  · exact ⟨v,hv,by unfold Point; omega⟩

/-- Only the required two-cost frontier states need port completions. -/
def Ports (E : Rel V) (A X : Finset V) (b : V) (n : ℕ) : Prop :=
  ∀ t ≤ n, ∃ P z, Port E P A X b z ∧ Point n t z

theorem merge (j : JoinData G A B X Y a b m 3)
    (left : Frontier (fused G B b) (insert b A) k)
    (right : Frontier (fused G A a) (insert a B) n)
    (lport : Ports (fused G B b) A X b k)
    (rport : Ports (fused G A a) B Y a n) : Frontier G (A ∪ B) (k+n) := by
  have lo : ∀ z, Play G (A ∪ B) z → ∃ t ≤ k+n, 104*(k+n)+t ≤ cost edges z ∧
      761*(k+n) ≤ cost flops z + 17*t + 2 := by
    intro z hz
    obtain ⟨u,v,hu,hv,h⟩ := zipPlay j.symm j.cut hz
    obtain ⟨p,hp,ep,fp⟩ := left.1 u hu
    obtain ⟨q,hq,eq,fq⟩ := right.1 v hv
    have e := h edges e_inc
    have f := h flops f_inc
    change cost edges u + cost edges v + 3 ≤ cost edges z + 3 at e
    change cost flops u + cost flops v + 16 ≤ cost flops z + 14 at f
    exact ⟨p+q,by omega,by omega,by omega⟩
  refine ⟨lo,?_⟩
  intro t ht
  obtain ⟨p,hp,q,hq,et⟩ : ∃ p ≤ k, ∃ q ≤ n, t = p+q :=
    ⟨min k t,by omega,t-k,by omega,by omega⟩
  obtain ⟨_,u,pu,eu,fu⟩ := lport p hp
  obtain ⟨_,v,pv,ev,fv⟩ := rport q hq
  obtain ⟨z,hz,h⟩ := upperOfPorts j pu pv
  have e := h edges e_inc
  have f := h flops f_inc
  change cost edges z + 3 ≤ cost edges u + cost edges v + 3 at e
  change cost flops z + 14 ≤ cost flops u + cost flops v + 16 at f
  obtain ⟨r,hr,er,fr⟩ := lo z hz
  exact ⟨z,hz,by unfold Point; omega⟩


inductive Tree : Rel V → Finset V → ℕ → Prop where
  | leaf {G : Rel V} {S} (h : Base G S) : Tree G S 1
  | join {G : Rel V} {A B X Y a b m k n}
      (j : JoinData G A B X Y a b m 3)
      (l : Tree (fused G B b) (insert b A) k) (r : Tree (fused G A a) (insert a B) n)
      (lp : Ports (fused G B b) A X b k)
      (rp : Ports (fused G A a) B Y a n) : Tree G (A ∪ B) (k+n)

theorem tree (h : Tree G S n) : Frontier G S n := by
  induction h with
  | leaf h => exact base h
  | join j _ _ p q l r => exact merge j l r p q

theorem constrained (h : Tree G S n) (hn : 0 < n) (d : ℕ) :
    let fill := fun z => cost edges z - (44*n+3)
    ∃ z, Play G S z ∧ fill z = 60*n-3 + min d n ∧
      cost flops z = 761*n-2-17*min d n ∧
      ∀ u, Play G S u → fill u ≤ 60*n-3+d → cost flops z ≤ cost flops u := by
  dsimp only
  obtain ⟨lo,hi⟩ := tree h
  obtain ⟨z,hz,e,f⟩ := hi (min d n) (min_le_right ..)
  refine ⟨z,hz,by omega,by omega,?_⟩
  intro u hu lim
  obtain ⟨p,hp,ep,fp⟩ := lo u hu
  omega

#print axioms base
#print axioms merge
#print axioms tree
#print axioms constrained
end Chol.Pareto


