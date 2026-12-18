import Fold
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T : Finset V} {v w : V} {E G : Rel V}
variable {ds : List ℕ}

lemma pairConn (sy : Sym E) (e : E v w) : Conn E {v,w} := by
  intro p h a ha b hb q
  rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hb with hb|hb
  · rwa [hb,←ha]
  · rw [mem_singleton] at hb
    subst a; subst b; exact h v (by simp) w (by simp) e q
  · rw [mem_singleton] at ha
    subst a; subst b; exact h w (by simp) v (by simp) (sy e) q
  · rw [mem_singleton] at ha hb
    rwa [hb,←ha]

lemma pairLive (h : w ∈ S) (n : w ≠ v) : live S {v,w} w = S.erase v := by
  ext y
  by_cases e : y = w
  · subst y; simp [h,n]
  · simp [e,and_comm]

lemma pairClique (c : Clique E T) :
    Clique (fused E {v,w} w) (T.erase v) :=
  fun _ a _ b n => .inl (c (mem_of_mem_erase a) (mem_of_mem_erase b) n)

/-- If all neighbors other than w form a clique, contracting vw is exactly
    the elimination graph on the remaining vertices, up to loops. -/
lemma elimSub (up : Sub G E S) (hv : v ∈ S) (cl : Clique G ((nb G S v).erase w)) :
    Sub (elim G v) (fused E {v,w} w) (S.erase v) := by
  intro i hi j hj n edge
  obtain ⟨iv,si⟩ := mem_erase.mp hi
  obtain ⟨jv,sj⟩ := mem_erase.mp hj
  rcases edge with u|⟨u,t⟩
  · exact .inl (up si sj n u)
  by_cases a : i = w
  · exact .inr (.inl ⟨a,v,by simp,up hv sj jv.symm t⟩)
  by_cases b : j = w
  · exact .inr (.inr ⟨b,v,by simp,up hv si iv.symm u⟩)
  exact .inl (up si sj n (cl
    (mem_erase.mpr ⟨a,mem_nb.mpr ⟨iv,si,u⟩⟩)
    (mem_erase.mpr ⟨b,mem_nb.mpr ⟨jv,sj,t⟩⟩) n))

/-- Rooted-minor safety. The same new continuation beats the given order
    simultaneously for all nondecreasing natural-valued costs. -/
theorem safeMinor (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w))
    (cert : ∃ B, Model G S (insert v (nb G S v)) B v w)
    (ord : Play G S ds) :
    ∃ us, Play (elim G v) (S.erase v) us ∧
      ∀ f, Inc f → f (nb G S v).card + cost f us ≤ cost f ds := by
  obtain ⟨B,m⟩ := cert
  obtain ⟨H,sh,up,r⟩ := ord.complete sy
  obtain ⟨K,sub,hk,kv,kw,size⟩ := liftMinor r (m.up up) sh
  obtain ⟨a,ra,ca⟩ := root r sh hk sub
  obtain ⟨wv,sw,e⟩ := mem_nb.mp hw
  have start : Active H S {v,w} w :=
    activeStart (B := ({v,w} : Finset V)) (S:=S) (b:=w) (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr sw⟩) (by simp) (pairConn sh (up hv sw wv.symm e))
  obtain ⟨b,rb,cb⟩ := ra.project sh start kw
  rw [pairLive sw wv, pairLive kw wv] at rb
  have endr := rb.join (finishClique (pairClique (w:=w) hk))
  obtain ⟨u,pu,cu⟩ := endr.realize (elimSub up hv cl)
  refine ⟨u,pu,fun f hf => ?_⟩
  rw [card_insert_of_not_mem (by simp)] at size
  have eq : (K.erase v).card = (nb G S v).card := by rw [card_erase_of_mem kv,size];omega
  have le := cu f hf
  rw [eq,cost_app] at le
  rw [ca f,size,ramp_succ,cost_cons]
  have t := cb f hf
  omega

/-- Each leg contains its terminal, avoids v,w and touches w. Disjoint
    connected legs are equivalent to paths disjoint except at w. -/
structure Fan (G : Rel V) (S X : Finset V) (v w : V) (L : V → Finset V) : Prop where
  inGraph : ∀ i ∈ X, L i ⊆ S
  includes : ∀ i ∈ X, i ∈ L i
  avoids : ∀ i ∈ X, v ∉ L i ∧ w ∉ L i
  conn : ∀ i ∈ X, Conn G (L i)
  dis : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∀ z ∈ L i, z ∉ L j
  reaches : ∀ i ∈ X, ∃ z ∈ L i, G w z

omit [DecidableEq V] in
lemma connOne (G : Rel V) (x : V) : Conn G {x} := by
  intro p _ a ha b hb q
  rw [mem_singleton] at ha hb
  rwa [hb,←ha]

lemma fanModel (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w)) {L : V → Finset V}
    (fan : Fan G S ((nb G S v).erase w) v w L) :
    ∃ B, Model G S (insert v (nb G S v)) B v w := by
  let X := (nb G S v).erase w
  let I := insert v (nb G S v)
  let B := fun i => if i ∈ X then L i else ({i} : Finset V)
  have casesI : ∀ i ∈ I, i = v ∨ i = w ∨ i ∈ X := by
    intro i hi
    rcases mem_insert.mp hi with e|e
    · exact .inl e
    by_cases z : i = w
    · exact .inr (.inl z)
    exact .inr (.inr (mem_erase.mpr ⟨z,e⟩))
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
    · subst i; exact ⟨w,holds w (mem_insert_of_mem hw),v,holds v hi,sy (mem_nb.mp hw).2.2⟩
    · exact (n e).elim
    obtain ⟨z,hz,e⟩ := fan.reaches i a
    exact ⟨w,holds w (mem_insert_of_mem hw),z,by simp [B,a,hz],e⟩
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases e : i ∈ X
    · simpa [B,e] using fan.inGraph i e
    have m : i ∈ S := (mem_insert.mp hi).elim (fun z => z.symm ▸ hv) (fun z => (mem_nb.mp z).2.1)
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
      exact ⟨v,holds v (mem_insert_self ..),a,holds a ha,(mem_nb.mp b).2.2⟩
    rcases casesI i hi with qi|qi|qi
    · subst i; exact ev j hj n.symm
    · subst i; exact ew j hj n.symm
    rcases casesI j hj with qj|qj|qj
    · subst j; exact (ev i hi n).rev sy
    · subst j; exact (ew i hi n).rev sy
    exact ⟨i,holds i hi,j,holds j hj,cl qi qj n⟩
  · intro a e
    rcases e with rfl|rfl <;> simp [B,X,hw]

/-- Main local safety theorem for actual fill-generating elimination. -/
theorem safeFan (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w)) {L : V → Finset V}
    (fan : Fan G S ((nb G S v).erase w) v w L) (ord : Play G S ds) :
    ∃ us, Play G S ((nb G S v).card :: us) ∧ Play (elim G v) (S.erase v) us ∧
      ∀ f, Inc f → cost f ((nb G S v).card :: us) ≤ cost f ds := by
  obtain ⟨u,h,t⟩ := safeMinor sy hv hw cl (fanModel sy hv hw cl fan) ord
  exact ⟨u,.step hv h,h,t⟩

#print axioms safeFan
end Chol

