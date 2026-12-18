import Zip
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S A B : Finset V} {a b : V} {E H : Rel V}
variable {ds : List ℕ} {k : ℕ}

lemma fusedSub (u : Sub E H (A ∪ B)) (sep : ∀ i ∈ A, i ∉ B) (hb : b ∈ B) :
    Sub (fused E B b) (fused H B b) (insert b A) := by
  have s : insert b A ⊆ A ∪ B := insert_subset_iff.mpr ⟨mem_union_right _ hb,subset_union_left⟩
  intro i hi j hj n g
  rcases g with g|⟨rfl,z,hz,e⟩|⟨rfl,z,hz,e⟩
  · exact .inl (u (s hi) (s hj) n g)
  · exact .inr (.inl ⟨rfl,z,hz,u (mem_union_right _ hz) (s hj)
      (fun t => sep j ((mem_insert.mp hj).resolve_left n.symm) (t ▸ hz)) e⟩)
  · exact .inr (.inr ⟨rfl,z,hz,u (mem_union_right _ hz) (s hi)
      (fun t => sep i ((mem_insert.mp hi).resolve_left n) (t ▸ hz)) e⟩)

/-- Lower bound for actual elimination on any connected cut. -/
theorem zipPlay (sy : Sym E) (cut : Cut E S A B a b k) (r : Play E S ds) :
    ∃ u v, Play (fused E B b) (insert b A) u ∧ Play (fused E A a) (insert a B) v ∧
      ∀ f, Inc f → cost f u + cost f v + (k-2)*f k ≤ cost f ds + cost f (ramp k) := by
  obtain ⟨H,sh,up,rh⟩ := r.complete sy
  obtain ⟨rfl,sep,ha,hb,e,ca,cb,kc,pa,pb,lo⟩ := cut
  have cy : Cut H (A ∪ B) A B a b k :=
    ⟨rfl,sep,ha,hb,up (mem_union_left _ ha) (mem_union_right _ hb)
      (fun z => sep a ha (z.symm ▸ hb)) e, ca.up (up.small subset_union_left),
      cb.up (up.small subset_union_right), kc.up up,pa,pb,lo⟩
  obtain ⟨u,v,p,q,l⟩ := zipChordal sh cy rh
  obtain ⟨_,p',cp⟩ := p.realize (fusedSub up sep hb)
  rw [union_comm] at up
  obtain ⟨_,q',cq⟩ := q.realize (fusedSub up (fun i h g => sep i g h) ha)
  exact ⟨_,_,p',q',fun f hf => le_trans
    (Nat.add_le_add_right (Nat.add_le_add (cp f hf) (cq f hf)) _) (l f hf)⟩
#print axioms zipPlay
end Chol

