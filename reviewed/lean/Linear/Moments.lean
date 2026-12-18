import RankExperiment
open Finset
noncomputable section
namespace LinearCode.Law
variable {V B : Type} [Zero V] [Fintype V] [DecidableEq V] [Fintype B]
abbrev rows (V : Type) [Zero V] [Fintype V] [DecidableEq V] := univ.erase (0:V)
abbrev num (B : Type) [Fintype B] : ℝ := Fintype.card B
abbrev P (V : Type) [Zero V] [Fintype V] [DecidableEq V] : ℝ := (rows V).card
def H (F : B → V → V) (b : B) (u y : V) : ℝ := if F b u = y then 1 else 0
def mean (F : B → V → V) (u y : V) := (∑ b, H F b u y) / num B
def S (F : B → V → V) (b : B) (y : V) := ∑ u ∈ rows V, H F b u y
def D (F : B → V → V) (b : B) (u y : V) := H F b u y - mean F u y
def T (F : B → V → V) (b : B) (y : V) := ∑ u ∈ rows V, D F b u y
def PairSymm (F : B → V → V) := ∀ u v w z : V, u ≠ 0 → v ≠ 0 → w ≠ 0 → z ≠ 0 →
  u ≠ v → w ≠ z → ∃ (p : V ≃ V), p 0 = 0 ∧ p u = w ∧ p v = z ∧
    (∃ e : B ≃ B, ∀ b x, F (e b) x = F b (p x)) ∧
    (∃ e : B ≃ B, ∀ b x, F (e b) x = p (F b x))

end LinearCode.Law
