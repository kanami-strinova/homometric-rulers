import ShortRows
import PrefixBound
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

lemma enough_points (big : bound r k ≤ m) : k ≤ Fintype.card (Points m) := by
  have h := (size_ok big).2.1
  rw [Fintype.card_prod,order]
  exact le_trans (show k ≤ 2^m by omega) (Nat.le_mul_of_pos_right _ (by positivity))

/-- One common initial profile and a rationally affinely independent family
    in the ordinary unlabelled induced-subset coordinates. -/
theorem size_lower (rk : r ≤ k) (big : bound r k ≤ m) :
    ∃ U : Finset (Switch m), U.card = Fintype.card (Index r k) + 1 ∧
    ∃ W : ↥U → Points m → Points m → ℤ,
      (∀ b, regular (W b)) ∧
      (∀ b c, ∀ F : SignGraph r, countType (W b) F = countType (W c) F) ∧
      Prefix.qIndep k W := by
  obtain ⟨p⟩ := place big
  obtain ⟨U,sz,ind⟩ := select_hosts p
  refine ⟨U,sz,fun b => host p b.val,fun b => reg p b.val,
    fun b c => common_profile p rk le_rfl b.val c.val,Prefix.indep_iff.mp ?_⟩
  intro z bal prof
  refine ind z ?_
  rintro (_|i)
  · simpa only [row,mul_one] using bal
  · exact Prefix.smaller_T prof (enough_points big) (weight_le i) (graph i)

theorem standard_lower (rk : r ≤ k) (big : bound r k ≤ m) :
    ∃ W : Fin (Fintype.card (Index r k) + 1) → Points m → Points m → ℤ,
      (∀ b, regular (W b)) ∧
      (∀ b c, ∀ F : SignGraph r, countType (W b) F = countType (W c) F) ∧
      Prefix.qIndep k W := by
  obtain ⟨U,sz,W,rr,fix,ind⟩ := size_lower rk big
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans sz)
  refine ⟨fun i => W (e.symm i),fun i => rr _,fun i j => fix _ _,?_⟩
  intro x bal prof i
  have h : (∑ a, x (e a)) = 0 := (Equiv.sum_comp e x).trans bal
  have hh (F : SignGraph k) : (∑ a, x (e a) * countType (W a) F) = 0 := by
    have t := Equiv.sum_comp e (fun j => x j * (countType (W (e.symm j)) F : ℚ))
    simpa only [Equiv.symm_apply_apply] using t.trans (prof F)
  simpa only [Equiv.apply_symm_apply] using ind _ h hh (e.symm i)

#print axioms standard_lower
#print axioms size_lower
end SRGAudit.Plant.Short
