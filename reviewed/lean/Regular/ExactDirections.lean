import Necessity
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

/-- A nonzero integer multiple in *any* fixed-parameter fibre
already forces the vanishing tests. -/
theorem forced (lo : 4 ≤ n) (room : n ≤ Fintype.card V) {d l mu : ℤ}
    (s : Common W d l mu) (s' : Common W' d l mu)
    (counts : ∀ F : SignGraph (n-1), countType W F = countType W' F)
    (v : ↥(graphs n) → ℤ) {c : ℤ} (hc : c ≠ 0)
    (scaled : ∀ F, diff n W W' F = c * v F) :
    ∀ A, Simple A → ¬ Core A → coord v A = 0 := by
  intro A h bad
  have z := necessary lo room s s' counts A h bad
  have e : c * coord v A = 0 := by
    simpa only [coord,scaled,mul_sum,mul_assoc] using z
  exact (mul_eq_zero.mp e).resolve_left hc

/-- Exact admissibility test on integer directions. It ranges over the
canonical unlabelled types. W and W' have identical lower profiles and
the prescribed common parameters. No isolation certificate is assumed. -/
theorem exact_directions (lo : 4 ≤ n) (v : ↥(graphs n) → ℤ) :
    (∀ A, Simple A → ¬ Core A → coord v A = 0) ↔
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ W W' : Points m → Points m → ℤ,
        regular W ∧ regular W' ∧
        (∀ i < n, ∀ F : SignGraph i, countType W F = countType W' F) ∧
        ∀ F, diff n W W' F = 2 * ((2:ℤ)^m)^n * v F := by
  constructor
  · exact all_directions lo v
  rintro ⟨m₀,h⟩
  let m := m₀+n
  obtain ⟨G,G',u,u',ct,eq⟩ := h m (Nat.le_add_right _ _)
  have room : n ≤ Fintype.card (Points m) := by
    rw [order_points]
    have h : n ≤ 2^m := le_trans (Nat.le_add_left n m₀) (Nat.lt_two_pow_self (n:=m)).le
    exact h.trans (Nat.le_self_pow (by decide) _)
  exact forced lo room (common_regular u) (common_regular u') (ct _ (by omega)) v
    (c:=2*((2:ℤ)^m)^n) (by positivity) eq

#print axioms forced
#print axioms exact_directions
end SRGAudit.Plant.Nec
