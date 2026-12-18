import General
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
variable {V : Type} [DecidableEq V] {S : Finset V} {v w : V} {G : Rel V}
variable {ds : List ℕ} {d r : ℕ}

theorem safeGeneral (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w)) {L : V → Finset V}
    (fan : Fan G S ((nb G S v).erase w) v w L) (ord : Play G S ds) :
    ∃ u, Play G S ((nb G S v).card :: u) ∧ Play (elim G v) (S.erase v) u ∧
      ∀ f : ℕ → R, Monotone f → value f ((nb G S v).card :: u) ≤ value f ds := by
  obtain ⟨u,p,q,t⟩ := safeFan sy hv hw cl fan ord
  exact ⟨u,p,q,extendCost (p.len.trans ord.len.symm) t⟩

/-- Exact forced loss in the sharp family. See sharp for its graph conditions
    and a fan whose size is the residual degree of the exceptional neighbor. -/
theorem sharpGeneral (h : r < d) :
    let G := exampleRel d r
    let S := range (d+1)
    Play G S ((r+1) :: ramp d) ∧ Play G S (d :: ramp d) ∧
    Play (elim G 0) (S.erase 0) (ramp d) ∧
    ∀ f : ℕ → R, Monotone f →
      (∀ t, Play G S t → value f ((r+1) :: ramp d) ≤ value f t) ∧
      (∀ u, Play (elim G 0) (S.erase 0) u → value f (d :: u) - value f ((r+1) :: ramp d)
          = f d - f (r+1)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,best,l,p,q,forced⟩ := sharp h
  refine ⟨best,forced,p,fun f hf => ⟨fun t ht => ?_,fun u hu => ?_⟩⟩
  · exact extendCost (best.len.trans ht.len.symm) (fun g hg => l g hg t ht) f hf
  · rw [q u hu,val_cons,val_cons,add_sub_add_right_eq_sub]
#print axioms safeGeneral
#print axioms sharpGeneral
end Chol

