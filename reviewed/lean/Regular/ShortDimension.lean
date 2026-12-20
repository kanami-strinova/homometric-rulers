import ShortLower
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

/-- Number of nonempty unlabelled graphs of order at most k, minimum degree
    three, and each component strictly larger than r. No multiplicativity or
    connectedness restriction on the whole graph is imposed. -/
def number (r k : ℕ) := ∑ i : Fin k, (kinds r (i.val+1)).card

lemma index_count : Fintype.card (Index r k) = number r k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,number]

/-- A fibre has affine dimension at least d precisely when it contains
    d+1 affinely independent points. Here the fibre can be chosen freely
    among those that are actually attained at the given host size. -/
def attainable (r k m d : ℕ) : Prop :=
  ∃ W : Fin (d+1) → Points m → Points m → ℤ,
    (∀ j, regular (W j)) ∧
    (∀ i j, ∀ F : SignGraph r, countType (W i) F = countType (W j) F) ∧
    Prefix.qIndep k W

theorem max_dimension (rk : r ≤ k) (big : bound r k ≤ m) :
    IsGreatest {d | attainable r k m d} (number r k) := by
  constructor
  · change attainable r k m (number r k)
    rw [← index_count]
    exact standard_lower rk big
  · intro d hd
    obtain ⟨W,regW,fix,ind⟩ := hd
    have h := Prefix.rational_upper rk (enough_points big)
      (fun j => Nec.common_regular (regW j)) fix ind
    rw [Fintype.card_fin,index_count] at h
    exact Nat.le_of_succ_le_succ h

/-- Shorter initial profiles. The upper bound holds at arbitrary common SRG
    parameters, with sharpness for all sufficiently large binary host sizes. -/
theorem shorter_initial_profiles (rk : r < k) :
    (∀ (V J : Type) [Fintype V] [DecidableEq V] [Fintype J]
       (W : J → V → V → ℤ) (d l μ : ℤ), k ≤ Fintype.card V →
       (∀ j, Nec.Common (W j) d l μ) →
       (∀ i j, ∀ F : SignGraph r, countType (W i) F = countType (W j) F) →
       Prefix.qIndep k W → Fintype.card J ≤ number r k + 1) ∧
    (∃ m₀ : ℕ, ∀ m ≥ m₀, IsGreatest {d | attainable r k m d} (number r k)) := by
  refine ⟨?_,bound r k,fun _ big => max_dimension rk.le big⟩
  intro V J _ _ _ W d l μ room common fix ind
  rw [← index_count]
  exact Prefix.rational_upper rk.le room common fix ind

#print axioms index_count
#print axioms max_dimension
#print axioms shorter_initial_profiles
end SRGAudit.Plant.Short
