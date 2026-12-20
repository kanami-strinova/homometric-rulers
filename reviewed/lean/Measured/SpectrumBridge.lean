import SpectrumKernel

namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [LinearOrder S] [Fintype D]

theorem gram_range (m : ℕ) :
    LinearMap.range (applyKernel (gram m) : Module.End ℂ (Tensor S D)) =
      LinearMap.range (rawOp false m) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    rw [raw_gram]
    exact Submodule.smul_mem _ _ ⟨f,rfl⟩
  · rintro _ ⟨f,rfl⟩
    have h : ((Fintype.card S).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (Fintype.card S)).ne'
    refine ⟨((Fintype.card S).factorial:ℂ) • f, ?_⟩
    rw [map_smul,raw_gram,smul_inv_smul₀ h]
    rfl

theorem gram_cut (m : ℕ) :
    LinearMap.range (applyKernel (gram m) : Module.End ℂ (Tensor S D)) ≤
      cutoff true m Finset.univ := by
  rw [gram_range]
  rintro _ ⟨f,rfl⟩
  exact raw_cut false m Finset.univ f

theorem gram_contracted (m : ℕ) (s : Finset S) (W : D → D → ℂ) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (applyKernel (gram m))) :
    contract s W f ∈ LinearMap.range (partialRaw false s m) := by
  rw [gram_range] at hf
  exact image_contract false m s (Finset.subset_univ _) W hf

#print axioms gram_range
#print axioms gram_cut
#print axioms gram_contracted
end PriorCheck.Slot
