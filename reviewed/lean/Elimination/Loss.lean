import Safe
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T : Finset V} {v w : V} {E G : Rel V}
variable {ds : List ℕ}

theorem minorLoss {I : Finset V} {r : ℕ} (num : I.card = r+1) (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w))
    (cert : ∃ B, Model G S I B v w)
    (ord : Play G S ds) :
    ∃ us, Play (elim G v) (S.erase v) us ∧
      ∀ f, Inc f → f r + cost f us ≤ cost f ds := by
  obtain ⟨B,m⟩ := cert
  obtain ⟨H,sh,up,run⟩ := ord.complete sy
  obtain ⟨K,sub,hk,kv,kw,size⟩ := liftMinor run (m.up up) sh
  obtain ⟨a,ra,ca⟩ := root run sh hk sub
  obtain ⟨wv,sw,e⟩ := mem_nb.mp hw
  have start : Active H S {v,w} w :=
    activeStart (B := ({v,w} : Finset V)) (S:=S) (b:=w) (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr sw⟩) (by simp) (pairConn sh (up hv sw wv.symm e))
  obtain ⟨b,rb,cb⟩ := ra.project sh start kw
  rw [pairLive sw wv, pairLive kw wv] at rb
  have endr := rb.join (finishClique (pairClique (w:=w) hk))
  obtain ⟨u,pu,cu⟩ := endr.realize (elimSub up hv cl)
  refine ⟨u,pu,fun f hf => ?_⟩
  rw [num] at size
  have eq : (K.erase v).card = r := by rw [card_erase_of_mem kv,size];omega
  have le := cu f hf
  rw [eq,cost_app] at le
  rw [ca f,size,ramp_succ,cost_cons]
  have t := cb f hf
  omega

lemma legsModel {X : Finset V} (sub : X ⊆ (nb G S v).erase w) (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G X) {L : V → Finset V}
    (fan : Fan G S X v w L) :
    ∃ B, Model G S (insert v (insert w X)) B v w := by
  let I := insert v (insert w X)
  let B := fun i => if i ∈ X then L i else ({i} : Finset V)
  have casesI : ∀ i ∈ I, i = v ∨ i = w ∨ i ∈ X := by simp [I]
  have neigh : insert w X ⊆ nb G S v := insert_subset_iff.mpr ⟨hw,fun _ h => mem_of_mem_erase (sub h)⟩
  have holds : ∀ i ∈ I, i ∈ B i := by
    intro i _
    unfold B
    split
    · exact fan.includes i (by assumption)
    · simp
  have left : ∀ i ∈ I, ∀ j ∈ X, i ∉ X → i ∉ L j := by
    intro i hi j hj ni
    rcases casesI i hi with rfl|rfl|e
    · exact (fan.avoids j hj).1
    · exact (fan.avoids j hj).2
    · exact (ni e).elim
  have ew : ∀ i ∈ I, i ≠ w → Touch G (B w) (B i) := by
    intro i hi n
    rcases casesI i hi with e|e|a
    · subst i; exact ⟨w,holds w (mem_insert_of_mem (mem_insert_self ..)),v,holds v hi,sy (mem_nb.mp hw).2.2⟩
    · exact (n e).elim
    obtain ⟨z,hz,e⟩ := fan.reaches i a
    exact ⟨w,holds w (mem_insert_of_mem (mem_insert_self ..)),z,by simp [B,a,hz],e⟩
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases e : i ∈ X
    · simpa [B,e] using fan.inGraph i e
    have m : i ∈ S := (mem_insert.mp hi).elim (fun z => z.symm ▸ hv) (fun z => (mem_nb.mp (neigh z)).2.1)
    simp [B,e,m]
  · exact fun i hi => ⟨i,holds i hi⟩
  · intro i hi j hj n z u t
    by_cases a : i ∈ X <;> by_cases b : j ∈ X <;> simp only [B,a,b,if_true,if_false,mem_singleton] at u t
    · exact fan.dis i a j b n z u t
    · exact left j hj i a b (t ▸ u)
    · exact left i hi j b a (u ▸ t)
    · exact n (u.symm.trans t)
  · intro i hi
    unfold B
    split
    · exact fan.conn i (by assumption)
    · exact connOne G i 
  · intro i hi j hj n
    have ev : ∀ a ∈ I, a ≠ v → Touch G (B v) (B a) := by
      intro a ha q
      have b := (mem_insert.mp ha).resolve_left q
      exact ⟨v,holds v (mem_insert_self ..),a,holds a ha,(mem_nb.mp (neigh b)).2.2⟩
    rcases casesI i hi with qi|qi|qi
    · subst i; exact ev j hj n.symm
    · subst i; exact ew j hj n.symm
    rcases casesI j hj with qj|qj|qj
    · subst j; exact (ev i hi n).rev sy
    · subst j; exact (ew i hi n).rev sy
    exact ⟨i,holds i hi,j,holds j hj,cl qi qj n⟩
  · intro a e
    have av : v ∉ X := fun h => (mem_nb.mp (mem_of_mem_erase (sub h))).1 rfl
    have aw : w ∉ X := fun h => (mem_erase.mp (sub h)).1 rfl
    rcases e with rfl|rfl <;> simp [B,av,aw]


/-- A fan to ANY subset of r terminals pays for f(r+1) out of the
    first-step charge f(deg v). A single continuation works for all f. -/
theorem partialFan {X : Finset V} (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w)) (sub : X ⊆ (nb G S v).erase w)
    {L : V → Finset V} (fan : Fan G S X v w L) (ord : Play G S ds) :
    ∃ us, Play G S ((nb G S v).card :: us) ∧ Play (elim G v) (S.erase v) us ∧
      ∀ f, Inc f → cost f ((nb G S v).card :: us) + f (X.card+1) ≤
        cost f ds + f (nb G S v).card := by
  have av : v ∉ X := fun h => (mem_nb.mp (mem_of_mem_erase (sub h))).1 rfl
  have aw : w ∉ X := fun h => (mem_erase.mp (sub h)).1 rfl
  have eq : (insert v (insert w X)).card = X.card + 1 + 1 := by
    rw [card_insert_of_not_mem (by simp [av,(mem_nb.mp hw).1.symm]),card_insert_of_not_mem aw]
  obtain ⟨u,h,t⟩ := minorLoss eq sy hv hw cl (legsModel sub sy hv hw (cl.sub sub) fan) ord
  refine ⟨u,.step hv h,h,fun f hf => ?_⟩
  have l := t f hf
  rw [cost_cons]
  omega
#print axioms partialFan
end Chol

