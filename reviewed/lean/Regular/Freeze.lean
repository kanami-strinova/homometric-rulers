import Binary
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
variable {X L : Type} [DecidableEq X]

theorem extend_on (e : X ≃ L) (S : Finset X) (f : X → L) (hi : Set.InjOn f (↑S)) :
    ∃ s : X ≃ L, ∀ x ∈ S, s x = f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨e, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨s,hs⟩ := ih (fun _ hx _ hy => hi (mem_insert_of_mem hx) (mem_insert_of_mem hy))
    let b := s.symm (f a)
    refine ⟨(Equiv.swap a b).trans s,?_⟩
    intro x hx
    change s (Equiv.swap a b x) = f x
    by_cases ha : x = a
    · simp [ha,b]
    · have hsx := hs x ((mem_insert.mp hx).resolve_left ha)
      have hb : x ≠ b := by
        intro h
        exact ha (hi hx (mem_insert_self ..) (hsx.symm.trans (by rw [h];simp [b])))
      rw [Equiv.swap_apply_of_ne_of_ne ha hb,hsx]

variable {m : ℕ}
open Bit

theorem values (N : Finset X) (a : X) (ha : a ∈ N) (size : N.card ≤ m+1) :
    ∃ f : X → Fin m → Bit, (∀ x, x ∉ N → f x = 0) ∧
     ∀ R : Finset X, R ⊆ N → ((∑ y ∈ R, f y) = 0 ↔ R = ∅ ∨ R = N) := by
  let U := N.erase a
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card (Fin m) by
      rw [Fintype.card_coe,Fintype.card_fin]
      unfold U
      rw [card_erase_of_mem ha]
      omega)
  let f := fun (x : X) (j : Fin m) =>
    if h : ∃ y, e y = j then
      (if x = a then o else 0) + (if x = h.choose.val then o else 0) else 0
  have ev (R : Finset X) (j : Fin m) : (∑ y ∈ R, f y) j = ∑ y ∈ R, f y j := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert b S hb ih => rw [sum_insert hb,sum_insert hb,Pi.add_apply,ih]
  have v (R : Finset X) (j : Fin m) (h : ∃ y, e y = j) :
      (∑ y ∈ R, f y) j =
        (if a ∈ R then o else 0) + (if h.choose.val ∈ R then o else 0) := by
    rw [ev]
    simp only [f,dif_pos h,sum_add_distrib,sum_ite_eq']
  refine ⟨f,?_,?_⟩
  · intro x hx
    funext j
    change f x j = 0
    unfold f
    split
    · next h =>
      have ne : x ≠ h.choose.val := fun eq => hx (eq.symm ▸ (mem_erase.mp h.choose.property).2)
      simp [ne,show x ≠ a from fun eq => hx (eq.symm ▸ ha)]
    · rfl
  intro R sub
  constructor
  · intro hz
    have test (x : X) (hx : x ∈ N) : a ∈ R ↔ x ∈ R := by
      by_cases eq : x = a
      · rw [eq]
      let y : U := ⟨x,mem_erase.mpr ⟨eq,hx⟩⟩
      have h : ∃ z, e z = e y := ⟨y,rfl⟩
      have p := v R (e y) h
      rw [hz,show h.choose = y from e.injective h.choose_spec] at p
      change (0:Bit) = (if a ∈ R then o else 0) + (if x ∈ R then o else 0) at p
      by_cases e1 : a ∈ R <;> by_cases e2 : x ∈ R <;> simp [e1,e2] at p ⊢
    by_cases en : a ∈ R
    · exact Or.inr (Subset.antisymm sub (fun x hx => (test x hx).mp en))
    · exact Or.inl (eq_empty_iff_forall_not_mem.mpr (fun x hx => en ((test x (sub hx)).mpr hx)))
  · rintro (rfl|rfl)
    · simp
    · funext j
      by_cases ex : ∃ y, e y = j
      · rw [v _ _ ex, if_pos ha, if_pos (mem_erase.mp ex.choose.property).2];rfl
      · rw [ev];simp only [f,dif_neg ex,sum_const_zero];rfl

theorem frozen (e : X ≃ (Fin m → Bit)) (x : X) (N : Finset X)
    (hx : x ∉ N) (degree : N = ∅ ∨ 3 ≤ N.card) (size : N.card ≤ m+1) :
    ∃ r : X ≃ (Fin m → Bit), r x = 0 ∧
     ∀ R : Finset X, R ⊆ N → ((∑ y ∈ R, r y) = 0 ↔ R = ∅ ∨ R = N) := by
  rcases degree with rfl|degree
  · refine ⟨(Equiv.swap x (e.symm 0)).trans e,by simp,?_⟩
    intro R sub
    have : R = ∅ := by simpa using sub
    simp [this]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨f,hf,zero⟩ := values N a ha size
  have nz (u : X) (hu : u ∈ N) : f u ≠ 0 := by
    intro h
    have p := (zero {u} (singleton_subset_iff.mpr hu)).mp (by simpa using h)
    rcases p with h'|h'
    · simp at h'
    · rw [← h', card_singleton] at degree;omega
  have inj : Set.InjOn f (↑(insert x N : Finset X)) := by
    intro u hu v hv eq
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with h|hv
    · exact h.symm
    · exact (nz v hv (eq.symm.trans (hf _ hx))).elim
    · exact (nz u hu (eq.trans (hf _ (h.symm ▸ hx)))).elim
    · by_contra ne
      have z : (∑ y ∈ ({u,v} : Finset X), f y) = 0 := by
        rw [sum_insert (by simp [ne]),sum_singleton,eq,(bits (Fin m)).two]
      have p := (zero {u,v} (insert_subset hu (singleton_subset_iff.mpr hv))).mp z
      rcases p with h'|h'
      · simp at h'
      · rw [← h', card_pair ne] at degree;omega
  obtain ⟨r,hr⟩ := extend_on e _ f inj
  refine ⟨r,(hr x (mem_insert_self ..)).trans (hf _ hx),?_⟩
  intro R sub
  rw [sum_congr rfl (show ∀ y ∈ R, r y = f y from
    fun _ hy => hr _ (mem_insert_of_mem (sub hy)))]
  exact zero R sub

#print axioms frozen
end SRGAudit.Plant
