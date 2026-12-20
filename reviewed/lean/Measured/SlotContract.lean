import SlotProject

/-! Actual contraction against a matrix in the complementary slots,
broadcast to the old coordinate space. -/
namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

abbrev Rest (s : Finset S) (D : Type) := {i : S // i ∉ s} → D

def patch (s : Finset S) (u : S → D) (a : Rest s D) (i : S) : D :=
  if h : i ∈ s then u i else a ⟨i, h⟩

omit [Fintype D] in
theorem patch_perm {b s : Finset S} (hb : b ⊆ s)
    {p : Equiv.Perm S} (hp : p ∈ subgroupSlots b) (u : S → D) (a : Rest s D) :
    patch s (u ∘ p) a = patch s u a ∘ p := by
  have hf : ∀ i, i ∉ s → p i = i :=
    fun i hi => (Finset.mem_filter.mp hp).2 i (fun h => hi (hb h))
  funext i
  by_cases h : i ∈ s
  · have h' : p i ∈ s := by
      by_contra he
      exact he ((p.injective (hf (p i) he)).symm ▸ h)
    simp [patch, h, h']
  · simp [patch, h, hf i h]

noncomputable def productRest (s : Finset S) (W : D → D → ℂ) (a b : Rest s D) : ℂ :=
  ∏ i, W (a i) (b i)

noncomputable def contract (s : Finset S) (W : D → D → ℂ) (f : Tensor S D) : Tensor S D :=
  (WithLp.equiv 2 _).symm fun x =>
    ∑ a : Rest s D, ∑ b : Rest s D, productRest s W a b *
      f (patch s x.1 a, patch s x.2 b)

theorem test_contract (alt : Bool) {b s : Finset S} (hb : b ⊆ s) (W : D → D → ℂ)
    (f : Tensor S D) (u v : S → D) :
    test alt b (contract s W f) u v =
      ∑ a : Rest s D, ∑ c : Rest s D,
        productRest s W a c * test alt b f (patch s u a) (patch s v c) := by
  change (∑ p ∈ subgroupSlots b, weight alt p * ∑ a : Rest s D, ∑ c : Rest s D,
    productRest s W a c * f (patch s (u ∘ p) a, patch s v c)) = _
  simp only [test, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [patch_perm hb hp, mul_left_comm]

theorem contract_cutoff (alt : Bool) (m : ℕ) {s t : Finset S}
    (hst : s ⊆ t) (W : D → D → ℂ) {f : Tensor S D} (hf : f ∈ cutoff alt m t) :
    contract s W f ∈ cutoff alt m s := by
  intro b hb hc u v
  rw [test_contract alt hb]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => by
    rw [hf b (hb.trans hst) hc, mul_zero]

theorem translate_preserves (alt : Bool) (m : ℕ) {s t : Finset S}
    (hst : s ⊆ t) (W : D → D → ℂ) (f : Tensor S D) :
    project alt m s (contract s W (project alt m t f)) =
      contract s W (project alt m t f) :=
  project_of_mem _ _ _ (contract_cutoff alt m hst _ (project_mem _ _ _ _))

#print axioms test_contract
#print axioms translate_preserves
end PriorCheck.Slot
