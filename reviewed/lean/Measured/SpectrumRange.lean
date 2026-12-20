import SpectrumBounds

namespace PriorCheck.Slot
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {χ : S → ℂ} {m : ℕ}

noncomputable def rawOp (alt : Bool) (m : ℕ) : Module.End ℂ (Tensor S D) where
  toFun := raw alt m Finset.univ
  map_add' f g := by simp only [raw,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [raw,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

def keeps (alt : Bool) (m : ℕ) (χ : S → ℂ) : Prop :=
  (∏ i, factor alt m χ i) ≠ 0

theorem raw_on_joint (alt : Bool) (hm : 0 < m) {f : Tensor S D} (hf : f ∈ joint χ) :
    rawOp alt m f = ((∏ i, factor alt m χ i : ℝ) : ℂ) • f := by
  by_cases hn : f = 0
  · rw [hn,map_zero,smul_zero]
  exact raw_full alt hm hf hn

theorem keeps_iff (alt : Bool) (hm : 0 < m) {f : Tensor S D} (hf : f ∈ joint χ) (hn : f ≠ 0) :
    keeps alt m χ ↔ raw alt m Finset.univ f ≠ 0 := by
  rw [raw_full alt hm hf hn]
  simp only [keeps,ne_eq,smul_eq_zero,Complex.ofReal_eq_zero,hn,or_false]

theorem range_joint (alt : Bool) (hm : 0 < m) :
    LinearMap.range (rawOp alt m : Module.End ℂ (Tensor S D)) =
      ⨆ χ : S → ℂ, ⨆ _ : keeps alt m χ, (joint χ : Submodule ℂ (Tensor S D)) := by
  apply le_antisymm
  · rw [← Submodule.map_top, ← chain_complete, Submodule.map_iSup]
    refine iSup_le fun χ => ?_
    rintro _ ⟨f,hf,rfl⟩
    rw [raw_on_joint alt hm hf]
    by_cases hk : keeps alt m χ
    · exact (le_iSup_of_le χ (le_iSup (fun _ : keeps alt m χ => (joint χ : Submodule ℂ (Tensor S D))) hk) :
        (joint χ : Submodule ℂ (Tensor S D)) ≤ _) (Submodule.smul_mem _ _ hf)
    · unfold keeps at hk
      rw [not_ne_iff.mp hk, Complex.ofReal_zero, zero_smul]
      exact Submodule.zero_mem _
  · refine iSup_le fun χ => iSup_le fun hk => ?_
    intro f hf
    have hc : ((∏ i, factor alt m χ i : ℝ) : ℂ) ≠ 0 := fun h => hk (Complex.ofReal_eq_zero.mp h)
    refine ⟨((∏ i, factor alt m χ i : ℝ) : ℂ)⁻¹ • f, ?_⟩
    rw [map_smul,raw_on_joint alt hm hf,inv_smul_smul₀ hc]

#print axioms range_joint
#print axioms keeps_iff
end PriorCheck.Slot
