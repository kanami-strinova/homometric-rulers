import PrefixClasses
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

/-- Integer affine independence in the literal induced-count coordinates. -/
def ProfileIndep (k : ℕ) (W : J → V → V → ℤ) :=
  ∀ z : J → ℤ, (∑ j, z j) = 0 → Profile k W z → ∀ j, z j = 0

def qIndep (k : ℕ) (W : J → V → V → ℤ) :=
  ∀ x : J → ℚ, (∑ j, x j) = 0 →
    (∀ F : SignGraph k, (∑ j, x j * countType (W j) F) = 0) → ∀ j, x j = 0

theorem indep_iff : ProfileIndep k W ↔ qIndep k W := by
  constructor
  · intro h x bal hz
    obtain ⟨D,nz,y,eq⟩ := Nec.clear x
    have zero : (∑ j, y j) = 0 := by
      apply Int.cast_injective (α:=ℚ)
      simp only [Int.cast_sum,Int.cast_zero,eq,←mul_sum,bal,mul_zero]
    have fit : Profile k W y := by
      intro F
      apply Int.cast_injective (α:=ℚ)
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_zero,eq,mul_assoc,←mul_sum,
        hz F,mul_zero]
    intro j
    exact (mul_eq_zero.mp ((eq j).symm.trans (by rw [h y zero fit j,Int.cast_zero]))).resolve_left nz
  · intro h z bal fit j
    have zero : (∑ i, (z i:ℚ)) = 0 := by exact_mod_cast bal
    have t : ∀ F : SignGraph k, (∑ i, (z i:ℚ) * countType (W i) F) = 0 := by
      intro F
      exact_mod_cast fit F
    exact_mod_cast h (fun i => (z i:ℚ)) zero t j

#print axioms indep_iff
end SRGAudit.Plant.Prefix
