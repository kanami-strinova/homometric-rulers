import RationalBasis
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

/-- Common parameters force the excluded coordinates to vanish.
Conversely, every integer vector passing exactly these tests is realized
after the indicated scaling at every sufficiently large power of two.
At each sufficiently large size one fixed family supplies a rational
basis indexed by the connected minimum-degree-three types. Here n is
the order of the patterns, and m is the exponent in q = 2^m. -/
theorem realization (lo : 4 ≤ n) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (W W' : V → V → ℤ)
        (d l mu : ℤ), n ≤ Fintype.card V → Common W d l mu → Common W' d l mu →
        (∀ F : SignGraph (n-1), countType W F = countType W' F) →
        Allowed (n:=n) (fun F => (diff n W W' F:ℚ))) ∧
    (∀ v : Types n → ℤ, (∀ A, Simple A → ¬ Core A → coord v A = 0) ↔
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ W W' : Points m → Points m → ℤ,
        regular W ∧ regular W' ∧
        (∀ i < n, ∀ F : SignGraph i, countType W F = countType W' F) ∧
        ∀ F, diff n W W' F = 2 * ((2:ℤ)^m)^n * v F) ∧
    (∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ W : Hosts n m, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ k < n, ∀ F : SignGraph k, countType (W []) F = countType (W [j]) F) ∧
      (Fintype.card (Cores n) = (types n).card) ∧
      (∀ x : Cores n → ℚ, Allowed (combination W x)) ∧
      (∀ v : Types n → ℚ, Allowed v → ∃! x : Cores n → ℚ, combination W x = v)) := by
  refine ⟨?_,exact_directions lo,threshold ((types n).card*n) n,fun m big =>
    rational_basis lo big⟩
  intro X _ _ G G' d l mu room h h' counts
  exact allowed_difference lo room h h' counts

#print axioms realization
end SRGAudit.Plant.Nec
