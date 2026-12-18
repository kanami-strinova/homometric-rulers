import ExactDirections
import Mathlib.Data.Rat.Cast.CharZero
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

abbrev Types (n : ℕ) := ↥(graphs n)
abbrev Cores (n : ℕ) := ↥(types n)
def ratCoord (v : Types n → ℚ) (A : Pattern n) :=
  ∑ F : Types n, v F * (kernel upper A F.val : ℚ)
def Allowed (v : Types n → ℚ) :=
  ∀ A : Pattern n, Simple A → ¬Core A → ratCoord v A = 0

theorem clear {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = d * x i := by
  let D := ∏ i, (x i).den
  have hp : 0 < D := prod_pos (fun i _ => Rat.den_pos (x i))
  refine ⟨D,Nat.cast_ne_zero.mpr hp.ne',fun i =>
    ((∏ j ∈ univ.erase i, (x j).den : ℕ) : ℤ)*(x i).num,?_⟩
  intro i
  have h : (x i).den ≠ 0 := (x i).den_pos.ne'
  have r := (div_eq_iff (show ((x i).den:ℚ) ≠ 0 by exact_mod_cast h)).mp (x i).num_div_den
  unfold D
  rw [←prod_erase_mul _ (fun j => (x j).den) (mem_univ i),Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul,r]
  ring

theorem rat_integral (v : Types n → ℚ) (hv : Allowed v) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ z : Types n → ℤ, (∀ i, (z i : ℚ) = d * v i) ∧
      ∀ A, Simple A → ¬Core A → coord z A = 0 := by
  obtain ⟨d,h,z,e⟩ := clear v
  refine ⟨d,h,z,e,?_⟩
  intro A sa bad
  apply Int.cast_injective (α:=ℚ)
  simp only [coord,Int.cast_sum,Int.cast_mul,Int.cast_zero,e,mul_assoc,←mul_sum]
  exact mul_eq_zero_of_right d (hv A sa bad)

theorem allowed_difference (lo : 4 ≤ n) (room : n ≤ Fintype.card V)
    {d l mu : ℤ} (s : Common W d l mu) (s' : Common W' d l mu)
    (counts : ∀ F : SignGraph (n-1), countType W F = countType W' F) :
    Allowed (n:=n) (fun F => (diff n W W' F:ℚ)) := by
  intro A sa bad
  have e := congrArg (fun t : ℤ => (t:ℚ)) (necessary lo room s s' counts A sa bad)
  simpa only [ratCoord,coord,Int.cast_sum,Int.cast_mul,Int.cast_zero] using e

#print axioms rat_integral
#print axioms allowed_difference
end SRGAudit.Plant.Nec
