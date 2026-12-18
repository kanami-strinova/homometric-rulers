import Main
namespace Sumsets
open Finset
theorem simple (b : Bool) (k : ℕ) (hk : 2 ≤ k) : 2*k-1 ≤ F b k := by
  let A := (range k).image (Nat.cast : ℕ → ℤ)
  have hA : Layer b k A := by
    refine ⟨?_,?_,?_,?_⟩
    · intro _ x hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      positivity
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    · exact mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩
    · unfold A
      rw [card_image_of_injective _ Nat.cast_injective,card_range]
  have hC : Cover A A (2*k-1) := by
    intro u hu
    have h := mem_range.mp hu
    exact ⟨_,mem_image.mpr ⟨u/2,mem_range.mpr (by omega),rfl⟩,
      _,mem_image.mpr ⟨u-u/2,mem_range.mpr (by omega),rfl⟩, by omega⟩
  exact le_F ⟨A,A,A,hA,hA,hA,hC,hC,hC⟩

#print axioms simple
#print axioms bound
#print axioms optimal
#print axioms le_F
end Sumsets
