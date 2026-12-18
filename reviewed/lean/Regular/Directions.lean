import GraphCounts
open Finset Classical
noncomputable section
namespace SRGAudit.Bridge
variable {I X L M : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype L] [DecidableEq L] [AddCommGroup L]

def delta (w : Pairing L) (π : X → X ≃ L) (O : I → I → Bool)
    (C : M → I → I → ℕ) (a b : M → X) (i j : M) :=
  histogram O (C i) (matrix w π (signs a b [])) -
  histogram O (C i) (matrix w π (signs a b [j]))

variable (w : Pairing L) (π : X → X ≃ L)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (C : M → I → I → ℕ) (sym : ∀ m i j, C m i j = C m j i) (loop : ∀ m i, C m i i = 0)
    (g : M → I → X) (gi : ∀ m, Function.Injective (g m)) (sc : ∀ m i j, C m i j < 2)
    (full : ∀ m i, ∃ j, C m i j = 1)
    (a b : M → X) (F : Family (fun x y => π x y) a b
      (fun i => parity (C i) (g i)) (Fintype.card I))
    (sep : ∀ i j, (isos (C i) (C j)).Nonempty → i = j)
include orientation sym loop gi sc full F sep

theorem single_axis [DecidableEq M] (i j : M) :
    delta w π O C a b i j =
      if i=j then 2*(Fintype.card L : ℤ)^Fintype.card I else 0 := by
  unfold delta
  rw [switch_histogram w π O orientation (C i) (sym i) (loop i) (sc i)
    C g gi sc full a b F [] [j] (by simp) (by simp)]
  by_cases e : i = j
  · subst j
    have self : (isos (C i) (C i)).Nonempty :=
      ⟨id,mem_isos.mpr ⟨Function.injective_id,fun _ _ => rfl⟩⟩
    simp [isoBalance,self]
  · have none : ¬ (isos (C i) (C j)).Nonempty := fun h => e (sep i j h)
    simp [isoBalance,none,e]

theorem axis_nonredundancy [Fintype M] (z : M → ℤ)
    (relation : ∀ i, (∑ j, z j * delta w π O C a b i j) = 0) :
    ∀ j, z j = 0 := by
  intro i
  have h := relation i
  simp only [single_axis w π O orientation C sym loop g gi sc full a b F sep,
    mul_ite,mul_zero, Fintype.sum_ite_eq] at h
  have pos : 0 < (Fintype.card L:ℤ) := by exact_mod_cast Fintype.card_pos
  exact (mul_eq_zero.mp h).resolve_right (by positivity)
end SRGAudit.Bridge
