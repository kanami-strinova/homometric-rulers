import StatWish
open Finset MeasureTheory Matrix
open scoped ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Stat
variable {I : Type} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ}

abbrev observations (h : S.PosDef) (N : ℕ) :=
  iid (realNormal (factor h)) (Fin N)

theorem forward_loss (h : S.PosDef) (N : ℕ)
    (L : (Fin (N/2) → I → ℂ) → ℝ≥0∞) (m : Measurable L) :
    (∫⁻ x, L (fromReal N x) ∂observations h N) =
    (∫⁻ z, L z ∂Wish.law (Fin (N/2)) (embed S)) :=
  (pair_forward h N).lintegral_comp m

theorem reverse_loss (h : S.PosDef) (N : ℕ)
    (L : (Fin N → I → ℝ) → ℝ≥0∞) (m : Measurable L) :
    (∫⁻ z, L (fun j => realView (z j)) ∂Wish.law (Fin N) (embed S)) =
    (∫⁻ x, L x ∂observations h N) :=
  (pair_reverse h N).lintegral_comp m

/-- The same likelihood Gram kernel on actual paired real observations.
The likelihood here belongs to the paired data: the odd last sample is discarded. -/
theorem observed_gram (N : ℕ) {A B : Wish.Mx I} (ha : A.PosDef) (hb : B.PosDef)
    (hp : (Wish.prec A B).PosDef) :
    (∫ x, Wish.likelihood A (fromReal N x) * Wish.likelihood B (fromReal N x)
      ∂observations (PosDef.one (n:=I) (R:=ℝ)) N) =
      (1 - (A - 1) * (B - 1)).det.re⁻¹ ^ (N/2) := by
  have mp := pair_forward (PosDef.one (n:=I) (R:=ℝ)) N
  rw [show embed (1 : Matrix I I ℝ) = 1 from map_one Complex.ofRealHom.mapMatrix] at mp
  have m : Measurable (fun z : Fin (N/2) → I → ℂ =>
      Wish.likelihood A z * Wish.likelihood B z) :=
    (Wish.likelihood_meas _).mul (Wish.likelihood_meas _)
  have e := integral_map (μ:=observations (PosDef.one (n:=I) (R:=ℝ)) N)
    mp.measurable.aemeasurable m.aestronglyMeasurable
  unfold observations at e
  rw [mp.map_eq,Wish.gram _ ha hb hp,Fintype.card_fin] at e
  exact e.symm

#print axioms forward_loss
#print axioms reverse_loss
#print axioms observed_gram
end PriorCheck.Stat