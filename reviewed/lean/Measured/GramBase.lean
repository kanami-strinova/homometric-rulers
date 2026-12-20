import WishNearby
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
open Matrix Filter Finset
open scoped Topology
noncomputable section
namespace PriorCheck.Gram
open Wish
variable {I : Type} [Fintype I] [DecidableEq I]

def kernel (a : ℕ) (X : Mx I) (z : ℂ) := (1 - z • X).det⁻¹ ^ a
def coeff (a : ℕ) (X : Mx I) (n : ℕ) : ℂ := iteratedDeriv n (kernel a X) 0 / n.factorial
def aux (a : ℕ) (X : Mx I) (j : ℕ) (z : ℂ) :=
  (X ^ (j+1) * (1 - z • X)⁻¹).trace * kernel a X z

lemma coeff_zero (a : ℕ) (X : Mx I) : coeff a X 0 = 1 := by
  simp [coeff,kernel]

lemma anSum {J : Type} (s : Finset J) (f : ℂ → J → ℂ) (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0) :
    AnalyticAt ℂ (fun z => ∑ j ∈ s, f z j) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact analyticAt_const
  | @insert i s hi ih => simp only [sum_insert hi]; exact (hf i).add ih

lemma anProd {J : Type} (s : Finset J) (f : ℂ → J → ℂ) (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0) :
    AnalyticAt ℂ (fun z => ∏ j ∈ s, f z j) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact analyticAt_const
  | @insert i s hi ih => simp only [prod_insert hi]; exact (hf i).mul ih

lemma anDet (M : ℂ → Mx I) (hm : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0) :
    AnalyticAt ℂ (fun z => (M z).det) 0 := by
  simp only [det_apply']
  apply anSum
  intro σ
  exact analyticAt_const.mul (anProd _ (fun z i => M z (σ i) i) fun i => hm _ _)

omit [Fintype I] in
lemma anEntry (X : Mx I) (i j : I) :
    AnalyticAt ℂ (fun z : ℂ => (1 - z • X) i j) 0 := by
  simp only [sub_apply,smul_apply,smul_eq_mul]
  exact analyticAt_const.sub (analyticAt_id.mul analyticAt_const)

lemma anInvDet (X : Mx I) :
    AnalyticAt ℂ (fun z : ℂ => (1 - z • X).det⁻¹) 0 :=
  (anDet _ (anEntry X)).inv (by simp)

lemma anInvEntry (X : Mx I) (i j : I) :
    AnalyticAt ℂ (fun z : ℂ => (1 - z • X)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def,smul_apply,smul_eq_mul,adjugate_apply,Ring.inverse_eq_inv]
  refine (anInvDet X).mul (anDet (fun z => (1 - z • X).updateRow j (Pi.single i 1)) ?_)
  intro r s
  simp only [updateRow_apply]
  split
  · exact analyticAt_const
  · exact anEntry _ _ _

lemma anKernel (a : ℕ) (X : Mx I) : AnalyticAt ℂ (kernel a X) 0 := (anInvDet X).pow a

lemma anAux (a : ℕ) (X : Mx I) (j : ℕ) : AnalyticAt ℂ (aux a X j) 0 := by
  have ht : AnalyticAt ℂ (fun z : ℂ => (X ^ (j+1) * (1 - z • X)⁻¹).trace) 0 := by
    simp only [trace,diag_apply,mul_apply]
    apply anSum
    intro i
    apply anSum
    intro k
    exact analyticAt_const.mul (anInvEntry X k i)
  exact ht.mul (anKernel a X)

#print axioms coeff_zero
#print axioms anKernel
#print axioms anAux
end PriorCheck.Gram