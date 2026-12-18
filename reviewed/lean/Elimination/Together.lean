import Optimal
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {U A X : Finset V} {z w : V} {G : Rel V}
variable {ds : List ℕ}

/-- Complete an elimination with prescribed first vertex, preserving its identity. -/
lemma startPort (s : Sym G) (hz : z ∈ U) (h : Play (elim G z) (U.erase z) ds) :
    ∃ K, Sym K ∧ Sub G K U ∧ Clique K (insert z (nb G U z)) ∧
      Run K U ∅ ((nb G U z).card :: ds) := by
    obtain ⟨J,sj,t,r⟩ := h.complete (symElim s)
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
    refine ⟨K,sy,up,?_,?_⟩
    · intro i hi j hj n
      rcases mem_insert.mp hi with rfl|iN <;> rcases mem_insert.mp hj with rfl|jN
      · exact (n rfl).elim
      · simpa [K] using (mem_nb.mp jN).2.2
      · simpa [K] using s (mem_nb.mp iN).2.2
      obtain ⟨a,b,c⟩ := mem_nb.mp iN
      obtain ⟨f,g,h⟩ := mem_nb.mp jN
      simp only [K,a,f,or_self,if_false]
      exact t (mem_erase.mpr ⟨a,b⟩) (mem_erase.mpr ⟨f,g⟩) n (.inr ⟨c,h⟩)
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

/-- The local fan certificate suffices for the input condition in zipCompose. -/
theorem readyFan (sy : Sym G) (eq : X = nb G (insert z A) z) (hw : w ∈ X)
    (cl : Clique G (X.erase w)) {L : V → Finset V}
    (fan : Fan G (insert z A) (X.erase w) z w L) : Ready G A X z := by
  subst X
  intro t h
  obtain ⟨_,_,r,c⟩ := safeFan sy (mem_insert_self ..) hw cl fan h
  obtain ⟨K,s,u,cp,p⟩ := startPort sy (mem_insert_self ..) r
  exact ⟨K,_,⟨s,u,cp,p⟩,c⟩
#print axioms readyFan
end Chol

