import RowPool
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
variable {X L : Type} [DecidableEq X] [Fintype X] [Fintype L] [AddCommGroup L]
attribute [local instance] rowsEquiv
variable (F : X → Finset X) (r : X → X ≃ L) (H : Finset X) (k : ℕ)

def boards := Fintype.piFinset (fun x => pool (F x) (r x))
def event (x : X) (T : Finset X) :=
  Fintype.piFinset (fun y => if y ∈ insert x T then risk (F y) (r y) (H ∪ T)
    else pool (F y) (r y))
def layer (x : X) (t : ℕ) :=
  (powersetCard t Hᶜ).biUnion (event F r H x)
def cost (h k : ℕ) := (2 * 2^(h+k))^(k+1)

theorem event_bound (fixed : ∀ y, F y ⊆ insert y H)
    (large : 2*(H.card+k) ≤ Fintype.card X)
    (x : X) (hx : x ∈ H) (T : Finset X) (hxT : x ∉ T) (ht : T.card ≤ k) :
    (event F r H x T).card * (Fintype.card X)^(T.card+1) ≤
      cost H.card k * (boards F r).card := by
  let D := insert x T
  let C := 2 * 2^(H.card+k)
  let q := Fintype.card X
  have eq (b : ℕ) : (∏ y : X, if y ∈ D then b else 1) = b^(T.card+1) := by
    rw [← prod_filter,show (univ.filter fun y => y ∈ D) = D by ext; simp,
      prod_const,card_insert_of_not_mem hxT]
  have h : (event F r H x T).card * q^(T.card+1) ≤ C^(T.card+1) * (boards F r).card := by
    unfold event boards
    rw [← eq q, ← eq C, Fintype.card_piFinset,Fintype.card_piFinset,
      ← prod_mul_distrib,← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro y _
    by_cases hy : y ∈ D
    · have ys : y ∈ H ∪ T := by
        rcases mem_insert.mp hy with he|he
        · exact mem_union_left _ (he ▸ hx)
        · exact mem_union_right _ he
      have sub : F y ⊆ H ∪ T := (fixed y).trans (insert_subset ys subset_union_left)
      simp only [D] at hy ⊢
      rw [if_pos hy,if_pos hy,if_pos hy]
      exact row_bound _ _ _ sub ((card_union_le _ _).trans (Nat.add_le_add_left ht _)) large
    · simp [D] at hy
      simp [D,hy.1,hy.2]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (show 0 < C by unfold C; positivity) (Nat.succ_le_succ ht)))

theorem layer_bound (fixed : ∀ y, F y ⊆ insert y H)
    (large : 2*(H.card+k) ≤ Fintype.card X) (pos : 0 < Fintype.card X)
    (x : X) (hx : x ∈ H) (t : ℕ) (ht : t ≤ k) :
    (layer F r H x t).card * Fintype.card X ≤ cost H.card k * (boards F r).card := by
  have h := scaled_union (powersetCard t Hᶜ) (event F r H x)
    (q := Fintype.card X ^ (t+1)) (b := cost H.card k * (boards F r).card) (by
      intro T hT
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
      rw [← sz]
      exact event_bound F r H k fixed large x hx T (fun e => mem_compl.mp (sub e) hx)
        (sz.le.trans ht))
  have h' := h.trans (Nat.mul_le_mul_right _ (choose_bound t Hᶜ))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos t)
  rw [pow_succ',← mul_assoc,mul_comm (_ ^ t)] at h'
  exact h'

def closed (s : X → X ≃ L) :=
  ∀ x ∈ H, ∀ T : Finset X, T ⊆ Hᶜ → T.card ≤ k →
    ∃ y ∈ insert x T, ∀ R : Finset X, R ⊆ H ∪ T → (∑ z ∈ R, s y z) = 0 → R ⊆ F y

theorem completion (fixed : ∀ y, F y ⊆ insert y H)
    (large : 2*(H.card+k) ≤ Fintype.card X)
    (rich : H.card*(k+1)*cost H.card k < Fintype.card X) :
    ∃ s : X → X ≃ L, (∀ x, ∀ y ∈ F x, s x y = r x y) ∧ closed F H k s := by
  have pos : 0 < Fintype.card X := Nat.zero_lt_of_lt rich
  let bad := H.biUnion (fun x => (range (k+1)).biUnion (layer F r H x))
  have h : bad.card * Fintype.card X ≤ H.card * ((k+1) * (cost H.card k * (boards F r).card)) := by
    refine scaled_union _ _ ?_
    intro x hx
    simpa only [card_range] using scaled_union (range (k+1)) (layer F r H x)
      (fun t ht => layer_bound F r H k fixed large pos x hx t (Nat.le_of_lt_succ (mem_range.mp ht)))
  have b : (boards F r).Nonempty :=
    ⟨r,Fintype.mem_piFinset.mpr (fun x => mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩)⟩
  have low : bad.card < (boards F r).card := by
    apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card X)
    refine lt_of_le_of_lt h ?_
    rw [mul_comm (boards F r).card,← mul_assoc,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right rich (card_pos.mpr b)
  obtain ⟨s,hs,nb⟩ := not_subset.mp (fun sub => (not_le.mpr low) (card_le_card sub))
  have hp := Fintype.mem_piFinset.mp (show s ∈ boards F r from hs)
  refine ⟨s,fun x => (mem_filter.mp (hp x)).2,?_⟩
  intro x hx T sub ht
  by_contra fail
  push_neg at fail
  apply nb
  refine mem_biUnion.mpr ⟨x,hx, mem_biUnion.mpr ⟨T.card,mem_range.mpr (Nat.lt_succ_of_le ht),
    mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨sub,rfl⟩,?_⟩⟩⟩
  refine Fintype.mem_piFinset.mpr ?_
  intro y
  split
  · next hy =>
      obtain ⟨R,hr,zero,nf⟩ := fail y hy
      exact mem_biUnion.mpr ⟨R,mem_powerset.mpr hr,mem_filter.mpr ⟨hp y,nf,zero⟩⟩
  · exact hp y

#print axioms completion
end SRGAudit.Plant
