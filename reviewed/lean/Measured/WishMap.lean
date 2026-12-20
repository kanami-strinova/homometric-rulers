import WishPush

open Finset MeasureTheory Matrix
open scoped Real ComplexConjugate ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Wish

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Mx I}

variable {R : Mx I}

def matAct (R : Mx I) {J : Type} (Z : J → I → ℂ) : J → I → ℂ :=
  fun j => R *ᵥ Z j

omit [DecidableEq I] in
theorem matAct_meas (R : Mx I) {J : Type} : Measurable (matAct (J:=J) R) := by
  unfold matAct mulVec dotProduct
  fun_prop

theorem law_map (J : Type) [Fintype J] (hr : IsUnit R) :
    (law J 1).map (matAct R) = law J (R * Rᴴ) := by
  letI := oneLaw_prob (cov_pos hr)
  letI := oneLaw_prob (PosDef.one (n:=I) (R:=ℂ))
  rw [law_iid J PosDef.one,law_iid J (cov_pos hr)]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (matAct_meas R) (MeasurableSet.univ_pi hs)]
  change Measure.pi (fun _ : J => oneLaw 1)
      (Set.univ.pi (fun j => (fun x => R *ᵥ x) ⁻¹' s j)) = _
  rw [Measure.pi_pi]
  apply prod_congr rfl
  intro j _
  have htm : Measurable (fun x => R *ᵥ x) := by unfold mulVec dotProduct; fun_prop
  rw [← oneLaw_map hr,Measure.map_apply htm (hs j)]

#print axioms law_map

end PriorCheck.Wish