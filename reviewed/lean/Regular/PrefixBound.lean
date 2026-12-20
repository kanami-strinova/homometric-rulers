import PrefixUpper
import PrefixAffine
import ShortElim
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable {d l μ : ℤ}

/-- A column of ones handles the affine offset even when there are no allowed graphs. -/
theorem size_upper (rk : r ≤ k) (room : k ≤ Fintype.card V)
    (s : ∀ j, Common (W j) d l μ)
    (fix : ∀ j l, ∀ F : SignGraph r, countType (W j) F = countType (W l) F)
    (h : ProfileIndep k W) :
    Fintype.card J ≤ Fintype.card (Short.Index r k) + 1 := by
  let X : J → Option (Short.Index r k) → ℤ := fun j o =>
    match o with
    | none => 1
    | some i => ∑ f, term (Short.graph i) (W j) f
  rw [← Fintype.card_option]
  apply Short.size_bound X
  intro z hz
  have bal : (∑ j, z j) = 0 := by simpa [X] using hz none
  exact h z bal ((equivalence rk room s fix bal).mpr (fun i => hz (some i)))

theorem rational_upper (rk : r ≤ k) (room : k ≤ Fintype.card V)
    (s : ∀ j, Common (W j) d l μ)
    (fix : ∀ j l, ∀ F : SignGraph r, countType (W j) F = countType (W l) F)
    (h : qIndep k W) :
    Fintype.card J ≤ Fintype.card (Short.Index r k) + 1 :=
  size_upper rk room s fix (indep_iff.mpr h)

#print axioms size_upper
#print axioms rational_upper
end SRGAudit.Plant.Prefix
