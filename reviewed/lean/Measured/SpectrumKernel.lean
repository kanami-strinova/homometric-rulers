import SpectrumContract
import SpectrumInverse

/-! Stability under all row-equivariant linear kernels, including tensor
    powers of two-sided matrix multiplication. -/
namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
variable (alt : Bool) (m : ℕ) (s : Finset S) {K : Kernel S D}

theorem kernel_act (h : EquivariantRows K) (p : Equiv.Perm S) (f : Tensor S D) :
    applyKernel K (act alt p f) = act alt p (applyKernel K f) := by
  ext x
  change (∑ y, K x y * (weight alt p * f (rowPerm p y))) =
    weight alt p * ∑ y, K (rowPerm p x) y * f y
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (rowPerm p) _ _ ?_
  intro y
  dsimp only
  rw [h p,mul_left_comm]

theorem kernel_raw (h : EquivariantRows K) (f : Tensor S D) :
    applyKernel K (raw alt m s f) = raw alt m s (applyKernel K f) := by
  unfold raw
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul,kernel_act alt h]

theorem image_both (A B : D → D → ℂ) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (partialRaw alt s m)) :
    applyKernel (both A B) f ∈ LinearMap.range (partialRaw alt s m) := by
  obtain ⟨g,hg⟩ := hf
  exact ⟨applyKernel (both A B) g,(kernel_raw alt m s (both_equivariant A B) g).symm.trans
    (congrArg (applyKernel (both A B)) hg)⟩

end PriorCheck.Slot

namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [LinearOrder S] [Fintype D]

theorem inverse_after_both {m a : ℕ} (hm : 0 < m) (hma : m < a)
    (A B : D → D → ℂ) {f : Tensor S D} (hf : f ∈ LinearMap.range (rawOp false m)) :
    let v := applyKernel (both A B) f
    ∃ g ∈ LinearMap.range (rawOp false m : Module.End ℂ (Tensor S D)),
      applyKernel (gram a) g = v ∧
        (inner (𝕜:=ℂ) v g).re ≤ (Fintype.card S).factorial / ((a:ℝ) - m)^Fintype.card S * ‖v‖^2 :=
  inverse_form hm hma (image_both false m Finset.univ A B hf)

#print axioms image_both
#print axioms inverse_after_both
end PriorCheck.Slot
