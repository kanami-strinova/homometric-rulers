import Lower
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T A B X Y : Finset V} {a b z : V}
variable {G H P Q : Rel V} {ds us : List ℕ} {k : ℕ}

def Bound (G : Rel V) (S : Finset V) (ds : List ℕ) :=
  ∃ us, Play G S us ∧ ∀ f, Inc f → cost f us ≤ cost f ds

lemma Bound.step {d : ℕ} (hz : z ∈ S) (l : (nb G S z).card ≤ d)
    (r : Bound (elim G z) (S.erase z) ds) : Bound G S (d::ds) := by
  obtain ⟨_,p,h⟩ := r
  exact ⟨_,.step hz p,fun f hf => Nat.add_le_add (hf l) (h f hf)⟩

lemma Run.trim (r : Run P S T ds) (hb : b ∈ T) :
    ∃ u, Run P (S.erase b) (T.erase b) u ∧ ∀ f, Inc f → cost f u ≤ cost f ds := by
  induction r with
  | stop => exact ⟨_,.stop _, fun _ _ => le_rfl⟩
  | @step U W x as hx cl hr ih =>
    obtain ⟨u,p,t⟩ := ih hb
    rw [erase_right_comm] at p
    have h : nb P (U.erase b) x ⊆ nb P U x := by
      intro i hi
      obtain ⟨n,m,e⟩ := mem_nb.mp hi
      exact mem_nb.mpr ⟨n,(mem_erase.mp m).2,e⟩
    have xb := (mem_erase.mp (hr.sub hb)).1.symm
    exact ⟨_,.step (mem_erase.mpr ⟨xb,hx⟩) (cl.sub h) p,
      fun f hf => Nat.add_le_add (hf (card_le_card h)) (t f hf)⟩

lemma peel (r : Run P A X ds) (sy : Sym G) (up : Sub G P A)
    (sep : ∀ i ∈ A, i ∉ B)
    (outside : ∀ i ∈ A, ∀ j ∈ B, G i j → i ∈ X)
    (cont : ∀ H, Sym H → Sub H G B →
      (∀ i ∈ X, ∀ j ∈ B, H i j → G i j) → Bound H (X ∪ B) us) :
    Bound G (A ∪ B) (ds ++ us) := by
  induction r generalizing G with
  | stop =>
    exact cont G sy (fun _ _ _ _ _ => id) (fun _ _ _ _ => id)
  | @step U W x as hx hc hr ih =>
    have no : ∀ j ∈ B, ¬ G x j := fun j hj g =>
      (mem_erase.mp (hr.sub (outside x hx j hj g))).1 rfl
    have inc : nb G (U ∪ B) x ⊆ nb P U x := by
      intro i hi
      obtain ⟨n,m,e⟩ := mem_nb.mp hi
      have ii := (mem_union.mp m).resolve_right (fun t => no i t e)
      exact mem_nb.mpr ⟨n,ii,up hx ii n.symm e⟩
    have extn : Sub (elim G x) P (U.erase x) := by
      intro i hi j hj n e
      obtain ⟨ni,mi⟩ := mem_erase.mp hi
      obtain ⟨nj,mj⟩ := mem_erase.mp hj
      rcases e with e|⟨e,g⟩
      · exact up mi mj n e
      exact hc (mem_nb.mpr ⟨ni,mi,up hx mi ni.symm e⟩)
        (mem_nb.mpr ⟨nj,mj,up hx mj nj.symm g⟩) n
    have fixed : ∀ i, ∀ j ∈ B, elim G x i j → G i j :=
      fun i j hj e => e.resolve_right (fun h => no j hj h.2)
    have eq : (U ∪ B).erase x = U.erase x ∪ B := by
      ext i
      by_cases t : i = x
      · subst i; simp [sep x hx]
      simp [t]
    rw [List.cons_append]
    apply Bound.step (mem_union_left _ hx) (card_le_card inc)
    rw [eq]
    apply ih (symElim sy) extn (fun i h => sep i (mem_erase.mp h).2)
      (fun i h j g e => outside i (mem_erase.mp h).2 j g (fixed i j g e))
    exact fun H s u c => cont H s (fun i hi j hj n e => fixed i j hj (u hi hj n e))
      (fun i hi j hj e => fixed i j hj (c i hi j hj e))

lemma bridge (m : V → V) (inj : Set.InjOn m ↑X) (y : ∀ i ∈ X, m i ∈ Y)
    (sep : ∀ i ∈ X, i ∉ Y)
    (miss : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ¬ G i (m j)) :
    Bound G (X ∪ Y) (List.replicate X.card Y.card ++ ramp Y.card) := by
  induction X using Finset.induction_on generalizing G with
  | empty =>
    simp only [empty_union,card_empty,List.replicate_zero,List.nil_append]
    have h : Clique (fun _ _ => True) Y := fun _ _ _ _ _ => trivial
    exact (finishClique h).realize (fun _ _ _ _ _ _ => trivial)
  | @insert x U hx ih =>
    have xx : x ∈ insert x U := mem_insert_self ..
    have su : U ⊆ insert x U := subset_insert ..
    have sx := sep x xx
    have iu : Set.InjOn m ↑U := fun _ a _ b eq => inj (su a) (su b) eq
    have skip : ∀ j ∈ U, ¬ G x (m j) :=
      fun j h => miss x xx j (su h) (fun e => hx (e.symm ▸ h))
    have eq : (insert x U ∪ Y).erase x = U ∪ Y := by
      ext i
      by_cases t : i = x
      · subst i; simp [hx,sx]
      simp [t]
    have cap : (nb G (insert x U ∪ Y) x).card ≤ Y.card := by
      let N := nb G (insert x U ∪ Y) x
      have dis : Disjoint N (U.image m) := by
        apply disjoint_left.mpr
        intro i hi t
        obtain ⟨j,hj,rfl⟩ := mem_image.mp t
        exact skip j hj (mem_nb.mp hi).2.2
      have sub : N ∪ U.image m ⊆ U ∪ Y := by
        intro i hi
        rcases mem_union.mp hi with h|h
        · rw [← eq]; exact nb_sub _ _ _ h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_union_right _ (y j (su hj))
      have l := card_le_card sub
      rw [card_union_of_disjoint dis,card_image_of_injOn iu,
        card_union_of_disjoint (disjoint_left.mpr (fun i h => sep i (su h)))] at l
      change N.card ≤ _
      omega
    rw [card_insert_of_not_mem hx,List.replicate_succ,List.cons_append]
    apply Bound.step (mem_union_left _ xx) cap
    rw [eq]
    exact ih iu (fun i h => y i (su h)) (fun i h => sep i (su h))
      (fun i a j b n e => miss i (su a) j (su b) n (e.resolve_right (fun h => skip j b h.2)))
end Chol

