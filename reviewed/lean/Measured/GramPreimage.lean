import SpectrumInverse
import GramFinite

namespace PriorCheck.Slot
open scoped InnerProductSpace
open Wish
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D] [DecidableEq D]
variable {a m : ℕ}

theorem symmetric_preimage (hm : 0 < m) (hma : m < a) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (rawOp false m)) (hs : ∀ p, move p f = f) :
    ∃ g ∈ hermSpan S D, applyKernel (gram a) g = f ∧
      (⟪f,g⟫_ℂ).re ≤ (Fintype.card S).factorial / ((a:ℝ) - m)^Fintype.card S * ‖f‖^2 := by
  obtain ⟨g,_,hg,hb⟩ := inverse_form hm hma hf
  refine ⟨symAverage g,hermSpan_of_symmetric (symAverage_symmetric g),
    symAverage_gram a hs hg,?_⟩
  rwa [symAverage_inner hs]

theorem finite_preimage (hm : 0 < m) (hma : m < a) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (rawOp false m)) (hs : ∀ p, move p f = f) :
    ∃ (L : Type) (_ : Fintype L) (X : L → Mx D) (w : L → ℂ), (∀ l, (X l).IsHermitian) ∧
      applyKernel (gram a) (∑ l, w l • purePower S (X l)) = f ∧
      (⟪f,∑ l, w l • purePower S (X l)⟫_ℂ).re ≤
        (Fintype.card S).factorial / ((a:ℝ) - m)^Fintype.card S * ‖f‖^2 := by
  obtain ⟨g,hg,he,hb⟩ := symmetric_preimage hm hma hf hs
  obtain ⟨L,i,X,w,hx,rfl⟩ := hermSpan_finite hg
  exact ⟨L,i,X,w,hx,he,hb⟩

#print axioms finite_preimage
end PriorCheck.Slot