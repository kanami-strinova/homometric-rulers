import SpectrumInsert

namespace PriorCheck.Slot
variable {S : Type} [DecidableEq S] [Fintype S] {i : S} {s : Finset S}

theorem slot_mem {q : Equiv.Perm S} : q ∈ subgroupSlots s ↔ ∀ x, x ∉ s → q x = x := by
  simp [subgroupSlots]

theorem slot_maps {q : Equiv.Perm S} (hq : q ∈ subgroupSlots s) (hi : i ∈ s) :
    q i ∈ s := by
  by_contra hn
  exact hn ((q.injective (slot_mem.mp hq _ hn)).symm ▸ hi)

theorem split_slots {A : Type*} [AddCommMonoid A] (hi : i ∉ s) (F : Equiv.Perm S → A) :
    ∑ p ∈ subgroupSlots (insert i s), F p =
      (∑ q ∈ subgroupSlots s, F q) +
      ∑ j ∈ s, ∑ q ∈ subgroupSlots s, F (Equiv.swap i j * q) := by
  have h : ∑ j ∈ insert i s, ∑ q ∈ subgroupSlots s, F (Equiv.swap i j * q) =
      ∑ p ∈ subgroupSlots (insert i s), F p := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun z => Equiv.swap i z.1 * z.2)
      (fun p => (p i, Equiv.swap i (p i) * p)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨hj,hq⟩ := Finset.mem_product.mp hz
      apply slot_mem.mpr
      intro x hx
      have hn : x ≠ i ∧ x ∉ s := by simpa using hx
      have ha : x ≠ z.1 := fun e => hx (e.symm ▸ hj)
      change Equiv.swap i z.1 (z.2 x) = x
      rw [slot_mem.mp hq x hn.2, Equiv.swap_apply_of_ne_of_ne hn.1 ha]
    · intro p hp
      have hj := slot_maps hp (Finset.mem_insert_self _ _)
      refine Finset.mem_product.mpr ⟨hj,slot_mem.mpr ?_⟩
      intro x hx
      change Equiv.swap i (p i) (p x) = x
      by_cases e : x = i
      · subst x
        simp
      have hn : x ∉ insert i s := by simp [e,hx]
      have ha : x ≠ p i := fun h => hn (h.symm ▸ hj)
      rw [slot_mem.mp hp x hn,Equiv.swap_apply_of_ne_of_ne e ha]
    · intro z hz
      have hq := (Finset.mem_product.mp hz).2
      have he : (Equiv.swap i z.1 * z.2) i = z.1 := by
        change Equiv.swap i z.1 (z.2 i) = z.1
        rw [slot_mem.mp hq _ hi, Equiv.swap_apply_left]
      simp [he,← mul_assoc]
    · intro p _
      simp [← mul_assoc]
  rw [← h,Finset.sum_insert hi]
  simp

#print axioms split_slots
end PriorCheck.Slot
