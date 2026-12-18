import Play
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T K : Finset V} {x y v w : V} {E H : Rel V}

/-- Connectivity, expressed by closure under edges. Empty sets are allowed. -/
def Conn (E : Rel V) (S : Finset V) : Prop :=
  ∀ p : V → Prop, (∀ a ∈ S, ∀ b ∈ S, E a b → p a → p b) →
    ∀ a ∈ S, ∀ b ∈ S, p a → p b

omit [DecidableEq V] in
lemma Conn.up (c : Conn E T) (h : Sub E H T) : Conn H T := by
  intro p l
  apply c p
  intro a ha b hb e pa
  by_cases n : a = b
  · exact n ▸ pa
  exact l a ha b hb (h ha hb n e) pa

omit [DecidableEq V] in
lemma Conn.next (c : Conn E T) (a : x ∈ T) (b : y ∈ T) (n : x ≠ y) :
    ∃ z ∈ T, z ≠ x ∧ E x z := by
  by_contra h
  have e := c (fun z => z = x) (by
    intro i _ j hj e u
    change i = x at u
    subst i
    by_contra f
    exact h ⟨j,hj,f,e⟩) x a y b rfl
  exact n e.symm

lemma Conn.drop (c : Conn E T) (s : Sym E) (t : T ⊆ S)
    (cl : Clique E (nb E S x)) : Conn E (T.erase x) := by
  by_cases h : x ∈ T
  · intro p l a ha b hb pa
    let q := fun u => if u = x then ∃ i ∈ T.erase x, E x i ∧ p i else p u
    have closed : ∀ i ∈ T, ∀ j ∈ T, E i j → q i → q j := by
      intro i hi j hj e u
      by_cases ei : i = x
      · subst i
        by_cases ej : j = x
        · exact ej.symm ▸ u
        simp only [q,if_pos rfl] at u
        obtain ⟨r,hr,er,pr⟩ := u
        simp only [q,if_neg ej]
        by_cases ne : r = j
        · exact ne ▸ pr
        exact l r hr j (mem_erase.mpr ⟨ej,hj⟩) (cl
          (mem_nb.mpr ⟨(mem_erase.mp hr).1,t (mem_of_mem_erase hr),er⟩)
          (mem_nb.mpr ⟨ej,t hj,e⟩) ne) pr
      · simp only [q,if_neg ei] at u
        by_cases ej : j = x
        · subst j
          exact if_pos rfl |>.mpr ⟨i,mem_erase.mpr ⟨ei,hi⟩,s e,u⟩
        simp only [q,if_neg ej]
        exact l i (mem_erase.mpr ⟨ei,hi⟩) j (mem_erase.mpr ⟨ej,hj⟩) e u
    have r := c q closed a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    simp only [q,if_neg (mem_erase.mp ha).1,if_neg (mem_erase.mp hb).1] at r
    exact r pa
  rw [erase_eq_of_not_mem h]
  exact c

def Touch (E : Rel V) (S T : Finset V) : Prop := ∃ a ∈ S, ∃ b ∈ T, E a b
omit [DecidableEq V] in
lemma Touch.rev (s : Sym E) (h : Touch E S T) : Touch E T S := by
  obtain ⟨i,hi,j,hj,e⟩ := h
  exact ⟨j,hj,i,hi,s e⟩

/-- Select a neighbor of a simplicial vertex in a connected branch.
    This transports every contact from the vertex to its replacement. -/
lemma Touch.left (t : Touch E S T) (u : S ⊆ K) (r : T ⊆ K) (c : Conn E S)
    (cl : Clique E (nb E K x)) (dis : ∀ z ∈ S, z ∉ T)
    (ne : (S.erase x).Nonempty) : Touch E (S.erase x) T := by
  obtain ⟨a,ha,b,hb,e⟩ := t
  by_cases eq : a = x
  · subst a
    obtain ⟨i,hi⟩ := ne
    obtain ⟨j,hj,n,g⟩ := c.next ha (mem_of_mem_erase hi) (mem_erase.mp hi).1.symm
    have bx : b ≠ x := fun q => dis x ha (q ▸ hb)
    exact ⟨j,mem_erase.mpr ⟨n,hj⟩,b,hb,cl (mem_nb.mpr ⟨n,u hj,g⟩)
      (mem_nb.mpr ⟨bx,r hb,e⟩) (fun z => dis j hj (z.symm ▸ hb))⟩
  exact ⟨a,mem_erase.mpr ⟨eq,ha⟩,b,hb,e⟩

/-- A complete minor represented by disjoint connected branch sets, with
    two distinguished singleton branches v and w. -/
structure Model (E : Rel V) (S I : Finset V) (B : V → Finset V) (v w : V) : Prop where
  valid : ∀ i ∈ I, B i ⊆ S
  nonempty : ∀ i ∈ I, (B i).Nonempty
  dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z ∈ B i, z ∉ B j
  conn : ∀ i ∈ I, Conn E (B i)
  touch : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Touch E (B i) (B j)
  pins : ∀ a, a = v ∨ a = w → a ∈ I ∧ B a = {a}

variable {I : Finset V} {B : V → Finset V}
omit [DecidableEq V] in
lemma Model.up (m : Model E S I B v w) (h : Sub E H S) : Model H S I B v w where
  valid := m.valid
  nonempty := m.nonempty
  dis := m.dis
  conn i hi := (m.conn i hi).up (h.small (m.valid i hi))
  touch i hi j hj n := by
    obtain ⟨a,ha,b,hb,e⟩ := m.touch i hi j hj n
    have ne : a ≠ b := fun z => m.dis i hi j hj n a ha (z.symm ▸ hb)
    exact ⟨a,ha,b,hb,h (m.valid i hi ha) (m.valid j hj hb) ne e⟩
  pins := m.pins

lemma Model.drop (m : Model E S I B v w) (sy : Sym E)
    (cl : Clique E (nb E S x)) (ne : ∀ i ∈ I, ((B i).erase x).Nonempty) :
    Model E (S.erase x) I (fun i => (B i).erase x) v w where
  valid i hi _ h := mem_erase.mpr ⟨(mem_erase.mp h).1,m.valid i hi (mem_of_mem_erase h)⟩
  nonempty := ne
  conn i hi := (m.conn i hi).drop sy (m.valid i hi) cl
  dis i hi j hj n z hz h := m.dis i hi j hj n z (mem_of_mem_erase hz) (mem_of_mem_erase h)
  touch i hi j hj n := by
    have p := (m.touch i hi j hj n).left (m.valid i hi) (m.valid j hj) (m.conn i hi)
      cl (m.dis i hi j hj n) (ne i hi)
    have q := (p.rev sy).left (m.valid j hj) (Subset.trans (erase_subset ..) (m.valid i hi))
      (m.conn j hj) cl (fun z hz h => m.dis j hj i hi n.symm z hz (mem_of_mem_erase h)) (ne j hj)
    exact q.rev sy
  pins a ha := by
    obtain ⟨i,p⟩ := m.pins a ha
    have u := ne a i
    rw [p] at u
    by_cases eq : a = x
    · subst a; simp at u
    exact ⟨i,by simp [p,Ne.symm eq]⟩

lemma Model.hit (m : Model E S I B v w) (cl : Clique E (nb E S x))
    (i : V) (hi : i ∈ I) (empty : ¬((B i).erase x).Nonempty)
    (sy : Sym E) :
    ∃ K ⊆ S, Clique E K ∧ v ∈ K ∧ w ∈ K ∧ K.card = I.card := by
  have only : ∀ z ∈ B i, z = x :=
    fun z hz => by_contra (fun n => empty ⟨z,mem_erase.mpr ⟨n,hz⟩⟩)
  have chooseN : ∀ j : V, ∃ b, j ∈ I → b ∈ B j ∧ (b = x ∨ b ∈ nb E S x) := by
    intro j
    by_cases hj : j ∈ I
    · by_cases n : i = j
      · subst j
        obtain ⟨a,ha⟩ := m.nonempty i hi
        exact ⟨a,fun _ => ⟨ha,.inl (only a ha)⟩⟩
      obtain ⟨a,ha,b,hb,e⟩ := m.touch i hi j hj n
      have ne := m.dis i hi j hj n a ha
      have ax := only a ha
      subst a
      exact ⟨b,fun _ => ⟨hb,.inr (mem_nb.mpr
        ⟨fun r => ne (r ▸ hb),m.valid j hj hb,e⟩)⟩⟩
    exact ⟨x,fun t => False.elim (hj t)⟩
  choose f hf using chooseN
  have inj : Set.InjOn f ↑I := by
    intro a ha b hb h
    by_contra g
    exact m.dis a ha b hb g (f a) (hf a ha).1 (h.symm ▸ (hf b hb).1)
  have pin : ∀ a, a = v ∨ a = w → a ∈ I.image f := by
    intro a e
    obtain ⟨ha,u⟩ := m.pins a e
    have p := (hf a ha).1
    rw [u] at p
    exact mem_image.mpr ⟨a,ha,mem_singleton.mp p⟩
  refine ⟨I.image f,?_,?_,pin v (.inl rfl),pin w (.inr rfl),card_image_of_injOn inj⟩
  · intro a h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact m.valid i hi (hf i hi).1
  · intro a ha b hb n
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases (hf i hi).2 with p|p <;> rcases (hf j hj).2 with q|q
    · exact False.elim (n (p.trans q.symm))
    · rw [p]; exact (mem_nb.mp q).2.2
    · rw [q]; exact sy (mem_nb.mp p).2.2
    · exact cl p q n

/-- Any complete minor with two singleton branches lifts to a clique
    through both distinguished vertices in every chordal completion. -/
theorem liftMinor {S : Finset V} {ds : List ℕ} {B : V → Finset V}
    (r : Run E S ∅ ds) (m : Model E S I B v w) (sy : Sym E) :
    ∃ K ⊆ S, Clique E K ∧ v ∈ K ∧ w ∈ K ∧ K.card = I.card := by
  cases r with
  | stop =>
    obtain ⟨i,_⟩ := m.pins v (.inl rfl)
    obtain ⟨z,hz⟩ := m.nonempty v i
    exact False.elim (not_mem_empty z (m.valid v i hz))
  | @step _ _ z zs hz cl h =>
    by_cases ne : ∀ i ∈ I, ((B i).erase z).Nonempty
    · obtain ⟨K,sub,a,b,c,d⟩ := liftMinor h (m.drop sy cl ne) sy
      exact ⟨K,Subset.trans sub (erase_subset ..),a,b,c,d⟩
    push_neg at ne
    obtain ⟨i,hi,empty⟩ := ne
    exact m.hit cl i hi empty sy
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hz
end Chol

