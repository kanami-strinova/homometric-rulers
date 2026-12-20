import SlotProject

/-! Subset inclusion-exclusion, applied to the actual complex slot projections. -/
namespace PriorCheck.Slot
variable {S D V : Type} [DecidableEq S] [AddCommGroup V] [Module ℂ V]

noncomputable def delta (F : Finset S → V) (s : Finset S) : V :=
  ∑ t ∈ s.powerset, (-1 : ℂ) ^ (s.card - t.card) • F t

theorem delta_insert (F : Finset S → V) (s : Finset S) (a : S) (ha : a ∉ s) :
    delta F (insert a s) = delta (fun t => F (insert a t)) s - delta F s := by
  unfold delta
  rw [Finset.sum_powerset_insert ha, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have h := Finset.card_le_card (Finset.mem_powerset.mp ht)
    rw [Finset.card_insert_of_not_mem ha, Nat.succ_sub h, pow_succ, mul_neg_one, neg_smul]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hat, Nat.add_sub_add_right]

theorem recover (F : Finset S → V) (s : Finset S) :
    ∑ t ∈ s.powerset, delta F t = F s := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [delta]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h : ∀ t ∈ s.powerset, delta F (insert a t) =
        delta (fun u => F (insert a u)) t - delta F t := by
      intro t ht
      exact delta_insert F t a fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, add_sub_cancel, ih]

theorem delta_vanish (F : Finset S → V) {s : Finset S} (hs : s.Nonempty)
    (h : ∀ t ⊆ s, F t = F s) : delta F s = 0 := by
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.insert_erase ha, delta_insert _ _ _ (Finset.not_mem_erase a s)]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := (Finset.mem_powerset.mp ht).trans (Finset.erase_subset a s)
  dsimp only
  rw [h t ht', h (insert a t) (Finset.insert_subset ha ht')]

variable [Fintype S] [Fintype D] (alt : Bool) (m : ℕ) (f : Tensor S D)

noncomputable def correction (s : Finset S) : Tensor S D :=
  delta (fun t => project alt m t f) s

theorem small_correction {s : Finset S} (hs : s.Nonempty) (hc : s.card ≤ m) :
    correction alt m f s = 0 := by
  apply delta_vanish _ hs
  intro t ht
  rw [project_small alt m f ((Finset.card_le_card ht).trans hc), project_small alt m f hc]

theorem recover_projection (s : Finset S) :
    ∑ t ∈ s.powerset, correction alt m f t = project alt m s f :=
  recover _ _

#print axioms small_correction
#print axioms recover_projection
end PriorCheck.Slot
