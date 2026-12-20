import SlotLocal

/-! The same functional gives the Taylor expansion and the correction formula. -/
namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

noncomputable def taylorAt (f : Tensor S D) (W : D → D → ℂ) (s : Finset S)
    (x : Tensor S D) : ℂ := ⟪f, diag (part sᶜ W) x⟫_ℂ

theorem split_power (W H : D → D → ℂ) :
    purePower S (W + H) = ∑ s ∈ (Finset.univ : Finset S).powerset,
      diag (part sᶜ W) (slotPower s H) := by
  ext x
  let L : Tensor S D →ₗ[ℂ] ℂ := { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change _ = L (∑ s ∈ (Finset.univ : Finset S).powerset, diag (part sᶜ W) (slotPower s H))
  rw [map_sum]
  change (∏ i, (W (x.1 i) (x.2 i) + H (x.1 i) (x.2 i))) = _
  simp_rw [add_comm (W _ _) (H _ _)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]
  rfl

theorem taylor_sum (f : Tensor S D) (W H : D → D → ℂ) :
    value f (W + H) =
      ∑ s ∈ (Finset.univ : Finset S).powerset, taylorAt f W s (slotPower s H) := by
  rw [value, split_power, inner_sum]
  rfl

theorem taylor_projected (alt : Bool) (m : ℕ) (f : Tensor S D) (W : D → D → ℂ) :
    value (project alt m Finset.univ f) W = value f W +
      ∑ s ∈ (Finset.univ : Finset S).powerset.filter (fun s => m < s.card),
        taylorAt f W s (correction alt m (slotPower s W) s) :=
  slot_translation alt m f W

#print axioms taylor_sum
#print axioms taylor_projected
end PriorCheck.Slot
