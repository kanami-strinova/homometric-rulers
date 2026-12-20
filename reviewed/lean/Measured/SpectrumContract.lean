import SpectrumStable
import SlotContract

namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
variable (alt : Bool) (m : ℕ) (s : Finset S)

theorem raw_eval (f : Tensor S D) (x : Index S D) :
    raw alt m s f x = ∑ p ∈ subgroupSlots s, (colouring m p * weight alt p) * f (rowPerm p x) := by
  let L : Tensor S D →ₗ[ℂ] ℂ :=
    { toFun := fun g => g x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change L (raw alt m s f) = _
  rw [raw,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul,mul_assoc]
  rfl

theorem raw_contract (W : D → D → ℂ) (f : Tensor S D) :
    raw alt m s (contract s W f) = contract s W (raw alt m s f) := by
  ext x
  rw [raw_eval]
  change (∑ p ∈ subgroupSlots s, (colouring m p * weight alt p) *
    ∑ a : Rest s D, ∑ c : Rest s D,
    productRest s W a c * f (patch s (x.1 ∘ p) a, patch s x.2 c)) =
    ∑ a : Rest s D, ∑ c : Rest s D,
    productRest s W a c * raw alt m s f (patch s x.1 a, patch s x.2 c)
  simp only [raw_eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [patch_perm (Finset.Subset.refl s) hp, mul_left_comm]
  rfl

theorem image_contract {t : Finset S} (hst : s ⊆ t) (W : D → D → ℂ) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (partialRaw alt t m)) :
    contract s W f ∈ LinearMap.range (partialRaw alt s m) := by
  obtain ⟨g,hg⟩ := image_nesting alt s hst m hf
  exact ⟨contract s W g,(raw_contract alt m s W g).trans (congrArg (contract s W) hg)⟩

#print axioms image_contract
end PriorCheck.Slot
