import Minor
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T A B : Finset V} {a b x : V} {E : Rel V}
variable {ds us : List ℕ}

/-- Collapse the connected set B to the representative b in B.
    Retain original adjacency outside B. -/
def fused (E : Rel V) (B : Finset V) (b : V) : Rel V := fun i j =>
  E i j ∨ (i = b ∧ ∃ z ∈ B, E z j) ∨ (j = b ∧ ∃ z ∈ B, E z i)

def live (S B : Finset V) (b : V) := insert b (S \ B)
@[simp] lemma mem_live {i : V} : i ∈ live S B b ↔ i = b ∨ i ∈ S ∧ i ∉ B := by
  simp [live]
lemma live_sub (sb : b ∈ S) (B : Finset V) : live S B b ⊆ S := by
  intro i u
  rcases mem_live.mp u with rfl|⟨hi,_⟩
  · exact sb
  · exact hi
/-- Every original edge to B still has a live representative in B. -/
structure Active (E : Rel V) (S B : Finset V) (b : V) : Prop where
  body : b ∈ B
  here : b ∈ S
  conn : Conn E (S ∩ B)
  witness : ∀ i ∈ S, i ∉ B → (∃ z ∈ B, E z i) → ∃ z ∈ S ∩ B, E z i
lemma activeStart (s : B ⊆ S) (h : b ∈ B) (c : Conn E B) : Active E S B b where
  body := h
  here := s h
  conn := by simpa only [inter_eq_right.mpr s] using c
  witness i _ _ := by rw [inter_eq_right.mpr s]; exact id

lemma Active.drop (m : Active E S B b) (sy : Sym E) (hx : x ≠ b)
    (cl : Clique E (nb E S x)) : Active E (S.erase x) B b where
  body := m.body
  here := mem_erase.mpr ⟨hx.symm,m.here⟩
  conn := by
    have e : S.erase x ∩ B = (S ∩ B).erase x := by ext; simp [and_assoc]
    rw [e]
    exact m.conn.drop sy inter_subset_left cl
  witness i hi ni u := by
    obtain ⟨z,hz,g⟩ := m.witness i (mem_of_mem_erase hi) ni u
    by_cases n : z = x
    · subst z
      obtain ⟨j,hj,t,l⟩ := m.conn.next hz (mem_inter.mpr ⟨m.here,m.body⟩) hx
      obtain ⟨sj,bj⟩ := mem_inter.mp hj
      refine ⟨j,mem_inter.mpr ⟨mem_erase.mpr ⟨t,sj⟩,bj⟩,?_⟩
      exact cl (mem_nb.mpr ⟨t,sj,l⟩) (mem_nb.mpr
        ⟨(mem_erase.mp hi).1,mem_of_mem_erase hi,g⟩) (fun h => ni (h ▸ bj))
    exact ⟨z,mem_inter.mpr ⟨mem_erase.mpr ⟨n,(mem_inter.mp hz).1⟩,
      (mem_inter.mp hz).2⟩,g⟩

def rep (B : Finset V) (b z : V) := if z ∈ B then b else z

lemma mapped_nb (m : Active E S B b) (sy : Sym E) (hx : x ∈ S) (nx : x ∉ B) :
    nb (fused E B b) (live S B b) x = (nb E S x).image (rep B b) := by
  have n : x ≠ b := fun h => nx (h.symm ▸ m.body)
  ext j
  constructor
  · intro hj
    obtain ⟨ne,u,e⟩ := mem_nb.mp hj
    rcases mem_live.mp u with eq|⟨h,g⟩
    · subst j
      have t : ∃ z ∈ B, E z x := by
        rcases e with e|e|e
        · exact ⟨b,m.body,sy e⟩
        · exact False.elim (n e.1)
        · exact e.2
      obtain ⟨z,hz,f⟩ := m.witness x hx nx t
      obtain ⟨p,q⟩ := mem_inter.mp hz
      exact mem_image.mpr ⟨z,mem_nb.mpr ⟨fun he => nx (he ▸ q),p,sy f⟩,by simp [rep,q]⟩
    have ne' : j ≠ b := fun h => g (h.symm ▸ m.body)
    have l : E x j := e.elim id (fun u => u.elim (fun v => (n v.1).elim)
      (fun v => (ne' v.1).elim))
    exact mem_image.mpr ⟨j,mem_nb.mpr ⟨ne,h,l⟩,by simp [rep,g]⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨ne,p,q⟩ := mem_nb.mp hz
    by_cases t : z ∈ B
    · rw [show rep B b z = b by simp [rep,t]]
      exact mem_nb.mpr ⟨n.symm,mem_live.mpr (.inl rfl),.inr (.inr ⟨rfl,z,t,sy q⟩)⟩
    rw [show rep B b z = z by simp [rep,t]]
    exact mem_nb.mpr ⟨ne,mem_live.mpr (.inr ⟨p,t⟩),.inl q⟩

lemma mapped_clique (sy : Sym E) (cl : Clique E S) :
    Clique (fused E B b) (S.image (rep B b)) := by
  intro i hi j hj n
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  have e := cl hp hq (fun z => n (congrArg (rep B b) z))
  by_cases u : p ∈ B <;> by_cases v : q ∈ B <;> simp only [rep,u,v,if_pos,if_true,if_false] at n ⊢
  · exact False.elim (n rfl)
  · exact .inr (.inl ⟨rfl,p,u,e⟩)
  · exact .inr (.inr ⟨rfl,q,v,sy e⟩)
  · exact .inl e

lemma projStep (sy : Sym E) (h : Active E S B b) (hx : x ∈ S)
    (cl : Clique E (nb E S x))
    (tail : Run (fused E B b) (live (S.erase x) B b) (live T B b) us) :
    ∃ a, Run (fused E B b) (live S B b) (live T B b) a ∧
      ∀ f, Inc f → cost f a ≤ cost f us + if x ∈ B then 0 else f (nb E S x).card := by
  by_cases nx : x ∈ B
  · have eq : live (S.erase x) B b = live S B b := by
      ext y; by_cases n : y = x <;> simp [n,nx]
    rw [eq] at tail
    exact ⟨us,tail,fun f _ => by simp [nx]⟩
  have n : x ≠ b := fun z => nx (z.symm ▸ h.body)
  have eq : live (S.erase x) B b = (live S B b).erase x := by
    ext y; by_cases t : y = x <;> simp [t,n]
  rw [eq] at tail
  have mp := mapped_nb h sy hx nx
  have c : Clique (fused E B b) (nb (fused E B b) (live S B b) x) := by
    rw [mp]; exact mapped_clique sy cl
  refine ⟨_,.step (mem_live.mpr (.inr ⟨hx,nx⟩)) c tail,fun f hf => ?_⟩
  rw [if_neg nx,cost_cons,mp,Nat.add_comm]
  exact Nat.add_le_add_left (hf card_image_le) _

lemma Run.project (r : Run E S T ds) (sy : Sym E) (h : Active E S B b) (bt : b ∈ T) :
    ∃ a, Run (fused E B b) (live S B b) (live T B b) a ∧
      ∀ f, Inc f → cost f a ≤ cost f ds := by
  induction r with
  | stop => exact ⟨[],.stop _,fun _ _ => le_rfl⟩
  | @step U W z as hz hc hr ih =>
    have nz := (mem_erase.mp (hr.sub bt)).1.symm
    obtain ⟨ts,rt,le⟩ := ih (h.drop sy nz hc) bt
    obtain ⟨a,ra,la⟩ := projStep sy h hz hc rt
    refine ⟨a,ra,fun f hf => ?_⟩
    have p := la f hf
    have q := le f hf
    rw [cost_cons]
    split at p <;> omega

/-- A nonterminal vertex survives on at most one side. -/
lemma Run.both (r : Run E S T ds) (sy : Sym E)
    (h : Active E S B b) (bt : b ∈ T) (l : Active E S A a) (at' : a ∈ T)
    (cover : ∀ z ∈ S, z ∈ A ∨ z ∈ B) :
    ∃ u v, Run (fused E B b) (live S B b) (live T B b) u ∧
      Run (fused E A a) (live S A a) (live T A a) v ∧
      ∀ f, Inc f → cost f u + cost f v ≤ cost f ds := by
  induction r with
  | stop => exact ⟨[],[],.stop _,.stop _,fun _ _ => le_rfl⟩
  | @step U W z as hz hc hr ih =>
    obtain ⟨ts,ws,rt,rw,le⟩ := ih
      (h.drop sy (mem_erase.mp (hr.sub bt)).1.symm hc) bt
      (l.drop sy (mem_erase.mp (hr.sub at')).1.symm hc) at'
      (fun v hv => cover v (mem_of_mem_erase hv))
    obtain ⟨u,ru,lu⟩ := projStep sy h hz hc rt
    obtain ⟨v,rv,lv⟩ := projStep sy l hz hc rw
    refine ⟨u,v,ru,rv,fun f hf => ?_⟩
    have p := lu f hf
    have q := lv f hf
    have t := le f hf
    rw [cost_cons]
    rcases cover z hz with a|b
    · rw [if_pos a] at q; split at p <;> omega
    · rw [if_pos b] at p; split at q <;> omega
end Chol

