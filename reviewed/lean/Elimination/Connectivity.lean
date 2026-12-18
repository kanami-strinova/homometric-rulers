import Upper
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {A B D X Y : Finset V} {a b : V} {G : Rel V}
variable {k : ℕ} {m : V → V}

lemma sideConn (kp : KConn (fused G B b) (insert b A) k) (out : b ∉ A)
    (h : D.card + 1 < k) : Conn G (A \ D) := by
  have c := kp (insert b D) (lt_of_le_of_lt (card_insert_le ..) h)
  have eq : insert b A \ insert b D = A \ D := by
    ext i
    by_cases e : i = b
    · subst i; simp [out]
    simp [e]
  rw [eq] at c
  apply c.up
  intro i hi j hj _ e
  rcases e with g|⟨rfl,_⟩|⟨rfl,_⟩
  · exact g
  · exact (out (mem_sdiff.mp hi).1).elim
  · exact (out (mem_sdiff.mp hj).1).elim

lemma sideHit (kp : KConn (fused G B b) (insert b A) k) (out : b ∉ A)
    (h : D.card < k) (hit : ∃ x ∈ D, x ∉ A) : Conn G (A \ D) := by
  obtain ⟨x,hx,n⟩ := hit
  have eq : A \ D = A \ D.erase x := by
    ext i
    by_cases e : i = x
    · subst i; simp [n]
    simp [e]
  rw [eq]
  exact sideConn kp out (by rw [card_erase_add_one hx]; exact h)

lemma oneSide (sy : Sym G) (kp : KConn (fused G B b) (insert b A) k) (hb : b ∈ B)
    (cb : Conn G B) (h : D.card < k) (avoid : ∀ i ∈ B, i ∉ D) :
    Conn G ((A ∪ B) \ D) := by
  intro p l
  have s : B ⊆ (A ∪ B) \ D := fun i hi => mem_sdiff.mpr ⟨mem_union_right A hi,avoid i hi⟩
  have t : insert b A \ D ⊆ (A ∪ B) \ D := by
    intro i hi
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp u with rfl|r
    · exact s hb
    exact mem_sdiff.mpr ⟨mem_union_left _ r,n⟩
  have y : b ∈ insert b A \ D := mem_sdiff.mpr ⟨mem_insert_self ..,avoid b hb⟩
  have f := cb p (fun i u j v => l i (s u) j (s v))
  have g := kp D h p (by
    intro i hi j hj e pi
    rcases e with e|⟨rfl,z,hz,e⟩|⟨rfl,z,hz,e⟩
    · exact l i (t hi) j (t hj) e pi
    · exact l z (s hz) j (t hj) e (f _ hb z hz pi)
    · exact f z hz _ hb (l i (t hi) z (s hz) (sy e) pi))
  have rel : ∀ i ∈ (A ∪ B) \ D, p i ↔ p b := by
    intro i hi
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    rcases mem_union.mp u with r|r
    · have j : i ∈ insert b A \ D := mem_sdiff.mpr ⟨mem_insert_of_mem r,n⟩
      exact ⟨g i j b y,g b y i j⟩
    exact ⟨f i r b hb,f b hb i r⟩
  exact fun i hi j hj h' => (rel j hj).mpr ((rel i hi).mp h')

lemma connJoin (sy : Sym G) (ca : Conn G A) (cb : Conn G B) (ha : a ∈ A)
    (hb : b ∈ B) (e : G a b) : Conn G (A ∪ B) := by
  intro p l
  have f := ca p (fun i u j v => l i (mem_union_left _ u) j (mem_union_left _ v))
  have g := cb p (fun i u j v => l i (mem_union_right _ u) j (mem_union_right _ v))
  have ab := l a (mem_union_left _ ha) b (mem_union_right _ hb) e
  have ba := l b (mem_union_right _ hb) a (mem_union_left _ ha) (sy e)
  intro i hi j hj t
  rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
  · exact f i u j v t
  · exact g b hb j v (ab (f i u a ha t))
  · exact f a ha j v (ba (g i u b hb t))
  · exact g i u j v t

lemma surviving (mt : Matching G A B X Y m) (size : D.card < X.card) :
    ∃ i ∈ X, i ∉ D ∧ m i ∉ D := by
  by_contra h
  let g (i : V) := if i ∈ D then i else m i
  have toD : ∀ i ∈ X, g i ∈ D := by
    intro i hi
    unfold g
    split
    · assumption
    · rename_i n
      by_contra f
      exact h ⟨i,hi,n,f⟩
  apply (Nat.not_le_of_lt size)
  apply card_le_card_of_injOn g toD
  intro i hi j hj t
  unfold g at t
  split at t <;> split at t
  · exact t
  · exact (mt.sep i (mt.left hi) (t.symm ▸ mt.right (mt.target j hj))).elim
  · exact (mt.sep j (mt.left hj) (t ▸ mt.right (mt.target i hi))).elim
  exact mt.inj hi hj t

/-- The two original graphs are represented by contracting opposite shores.
    Their port vertices are renamed b and a, respectively. -/
theorem zipCut (sy : Sym G) (mt : Matching G A B X Y m) (ed : ∀ i ∈ X, G i (m i))
    (ha : a ∈ A) (hb : b ∈ B) (e : G a b) (cx : X.card = k) (cy : Y.card = k)
    (lo : 2 ≤ k) (kp : KConn (fused G B b) (insert b A) k)
    (kq : KConn (fused G A a) (insert a B) k) : Cut G (A ∪ B) A B a b k := by
  have an := mt.sep a ha
  have bn : b ∉ A := fun h => mt.sep b h hb
  have sm : (∅ : Finset V).card + 1 < k := by simpa using (show 1 < k by omega)
  have ca := sideConn kp bn sm
  have cb := sideConn kq an sm
  rw [sdiff_empty] at ca cb
  refine ⟨rfl,mt.sep,ha,hb,e,ca,cb,?_,cx ▸ card_le_card mt.left,cy ▸ card_le_card mt.right,lo⟩
  intro D h
  by_cases da : ∃ i ∈ D, i ∈ A
  · by_cases db : ∃ i ∈ D, i ∈ B
    · obtain ⟨u,ud,ua⟩ := da
      obtain ⟨v,vd,vb⟩ := db
      have f := sideHit kp bn h ⟨v,vd,fun t => mt.sep v t vb⟩
      have g := sideHit kq an h ⟨u,ud,mt.sep u ua⟩
      obtain ⟨i,hi,x,y⟩ := surviving (D := D) mt (by rw [cx]; exact h)
      rw [union_sdiff_distrib]
      exact connJoin sy f g (mem_sdiff.mpr ⟨mt.left hi,x⟩)
        (mem_sdiff.mpr ⟨mt.right (mt.target i hi),y⟩) (ed i hi)
    exact oneSide sy kp hb cb h (fun i hi u => db ⟨i,u,hi⟩)
  rw [union_comm]
  exact oneSide sy kq ha ca h (fun i hi u => da ⟨i,u,hi⟩)
#print axioms zipCut
end Chol

