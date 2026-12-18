import Completion
import Freeze
import Component
import Many
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
variable {X L M : Type} [DecidableEq X] [Fintype X] [AddCommGroup L]
  {H : Finset X} {k : ℕ} {N : X → Finset X}

def neigh (P : X → X → ℕ) (x : X) : Finset X :=
  univ.filter (fun y => x ≠ y ∧ P x y = 1)

lemma in_neigh {P : X → X → ℕ} {x y : X} :
    y ∈ neigh P x ↔ x ≠ y ∧ P x y = 1 := by simp [neigh]

lemma sum_neigh (P : X → X → ℕ) (small : ∀ x y, P x y < 2) (x : X)
    (f : X → L) (diag : f x = 0) :
    ∑ y ∈ neigh P x, f y = ∑ y, P x y • f y := by
  rw [neigh,sum_filter]
  refine sum_congr rfl ?_
  intro y _
  by_cases h : x = y
  · subst y; simp [diag]
  have : P x y = 1 ∨ P x y = 0 := by have := small x y;omega
  rcases this with e|e <;> simp [e,h]

structure Prepared (H : Finset X) (N : X → Finset X) (k : ℕ) (s : X → X ≃ L) : Prop where
  diag : ∀ x, s x x = 0
  empty : ∀ x, x ∉ H → N x = ∅
  zeros : ∀ x, ∀ R : Finset X, R ⊆ N x → ((∑ y ∈ R, s x y) = 0 ↔ R = ∅ ∨ R = N x)
  free : closed (fun x => insert x (N x)) H k s

theorem prepare {m : ℕ} (q : Fintype.card X = 2^m)
    (diag : ∀ x, x ∉ N x) (empty : ∀ x, x ∉ H → N x = ∅)
    (inside : ∀ x, N x ⊆ H)
    (degree : ∀ x, N x = ∅ ∨ 3 ≤ (N x).card) (width : ∀ x, (N x).card ≤ m+1)
    (large : 2*(H.card+k) ≤ Fintype.card X)
    (rich : H.card*(k+1)*cost H.card k < Fintype.card X) :
    ∃ s : X → X ≃ (Fin m → Bit), Prepared H N k s := by
  let e := Fintype.equivOfCardEq (q.trans (order m).symm)
  choose r hr hc using fun x => frozen e x (N x) (diag x) (degree x) (width x)
  obtain ⟨s,hs,cl⟩ := completion (fun x => insert x (N x)) r H k
    (fun y => insert_subset (mem_insert_self ..) ((inside y).trans (subset_insert ..)))
    large rich
  refine ⟨s,fun x => (hs _ _ (mem_insert_self ..)).trans (hr x),empty,?_,cl⟩
  intro x R sub
  rw [sum_congr rfl (show ∀ y ∈ R, s x y = r x y from
    fun _ hy => hs _ _ (mem_insert_of_mem (sub hy)))]
  exact hc x R sub

variable {s : X → X ≃ L}
theorem forced (ready : Prepared H N k s)
    {S : Finset X} {P : X → X → ℕ} (size : S.card ≤ k) (sym : ∀ x y, P x y = P y x)
    (small : ∀ x y, P x y < 2) (out : ∀ x y, x ∉ S → P x y = 0)
    (ok : ∀ x, (∑ y, P x y • s x y) = 0) (x : X) (hx : x ∈ H) (act : (neigh P x).Nonempty) :
    neigh P x = N x := by
  let T := S.filter (fun y => y ∉ H ∧ (neigh P y).Nonempty)
  have sub : T ⊆ Hᶜ := fun _ ht => mem_compl.mpr (mem_filter.mp ht).2.1
  have bound : T.card ≤ k := (card_filter_le _ _).trans size
  have cover (z : X) : neigh P z ⊆ H ∪ T := by
    intro y hy
    by_cases h : y ∈ H
    · exact mem_union_left _ h
    obtain ⟨ne,edge⟩ := in_neigh.mp hy
    rw [sym] at edge
    have ys : y ∈ S := by by_contra hh; rw [out _ _ hh] at edge;omega
    exact mem_union_right _ (mem_filter.mpr ⟨ys,h,⟨z,in_neigh.mpr ⟨ne.symm,edge⟩⟩⟩)
  obtain ⟨y,hy,h⟩ := ready.free x hx T sub bound
  have ny : neigh P y ⊆ N y := by
    have p := h _ (cover y) ((sum_neigh P small y (s y) (ready.diag y)).trans (ok y))
    intro z hz
    exact (mem_insert.mp (p hz)).resolve_left (in_neigh.mp hz).1.symm
  rcases mem_insert.mp hy with rfl|ht
  · exact ((ready.zeros _ _ ny).mp ((sum_neigh P small _ _ (ready.diag _)).trans (ok _))).resolve_left
      act.ne_empty
  · obtain ⟨_,no,yes⟩ := mem_filter.mp ht
    rw [ready.empty _ no] at ny
    exact (yes.ne_empty (by simpa using ny)).elim

structure Block (H : Finset X) (N : X → Finset X) (k : ℕ)
    (B : X → X → ℕ) (U : Finset X) (a b : X) : Prop where
  hU : U ⊆ H
  size : U.card = k
  sym : ∀ x y, B x y = B y x
  small : ∀ x y, B x y < 2
  diag : ∀ x, B x x = 0
  out : ∀ x y, x ∉ U → B x y = 0
  same : ∀ x ∈ U, neigh B x = N x
  connect : ∀ x ∈ U, reach B a x
  mark : B a b = 1

variable {U : Finset X} {a b : X} {B : X → X → ℕ}
theorem Block.marked (d : Block H N k B U a b) : a ∈ U := by
  by_contra h
  have e := d.mark
  rw [d.out _ _ h] at e;omega

theorem lock (ready : Prepared H N k s) (d : Block H N k B U a b) :
    Locked (fun x y => s x y) a b B k := by
  intro S P size sym small out ok hit
  have ab : a ≠ b := by
    intro eq
    have e := d.mark
    rw [eq,d.diag] at e;omega
  have active (x : X) (hx : x ∈ U) : x ∈ U ∧ (neigh P x).Nonempty := by
    refine d.connect x hx (fun z => z ∈ U ∧ (neigh P z).Nonempty)
      ⟨d.marked,⟨b,in_neigh.mpr ⟨ab,hit⟩⟩⟩ ?_
    intro z y hz ne e
    have yu : y ∈ U := by
      by_contra hy
      rw [d.sym,d.out _ _ hy] at e;omega
    have h := forced ready size sym small out ok z (d.hU hz.1) hz.2
    rw [← d.same _ hz.1] at h
    have edge : y ∈ neigh P z := h.symm ▸ (in_neigh.mpr ⟨ne,e⟩ : y ∈ neigh B z)
    exact ⟨yu, ⟨z,in_neigh.mpr ⟨ne.symm,(sym y z).trans (in_neigh.mp edge).2⟩⟩⟩
  have us : U ⊆ S := by
    intro x hx
    obtain ⟨y,hy⟩ := (active x hx).2
    have e := (in_neigh.mp hy).2
    by_contra no
    rw [out _ _ no] at e;omega
  have eq : U = S := eq_of_subset_of_card_le us (size.trans d.size.ge)
  refine ⟨eq ▸ d.size,?_⟩
  intro x y ne
  by_cases hx : x ∈ U
  · have he := (forced ready size sym small out ok x (d.hU hx) (active x hx).2).trans
      (d.same x hx).symm
    have same : P x y = 1 ↔ B x y = 1 := by
      simpa only [in_neigh, iff_true_intro ne, true_and] using
        (show y ∈ neigh P x ↔ y ∈ neigh B x by rw [he])
    have := small x y
    have := d.small x y
    omega
  · rw [d.out _ _ hx,out _ _ (eq ▸ hx)]

theorem assemble (ready : Prepared H N k s)
    (V : M → Finset X) (C : M → X → X → ℕ) (u v : M → X)
    (d : ∀ i, Block H N k (C i) (V i) (u i) (v i))
    (disj : ∀ i j, i ≠ j → u j ∉ V i) :
    Family (fun x y => s x y) u v C k := by
  refine ⟨fun i => (d i).diag,fun i => lock ready (d i),?_,fun i => (d i).mark,?_⟩
  · intro i x
    by_cases hx : x ∈ V i
    · rw [← sum_neigh (C i) (d i).small x (s x) (ready.diag x), (d i).same x hx]
      exact (ready.zeros x _ (Subset.refl _)).mpr (Or.inr rfl)
    · simp [(d i).out x _ hx]
  · exact fun i j h => (d i).out _ _ (disj i j h)

#print axioms prepare
#print axioms forced
#print axioms lock
#print axioms assemble
end SRGAudit.Plant
