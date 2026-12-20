import StatPair
import GaussianStein
open Finset MeasureTheory LinearCode.Gauss LinearCode.Gauss.Normal
noncomputable section
namespace PriorCheck.Stat
variable {I D : Type} [Fintype D]

def realLin (A : I → D → ℝ) (x : D → ℝ) (i : I) := ∑ j, A i j * x j
def complexLin (A : I → D → ℝ) (x : D → ℂ) (i : I) := ∑ j, (A i j : ℂ) * x j

lemma realLin_meas (A : I → D → ℝ) : Measurable (realLin A) :=
  measurable_pi_lambda _ fun _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_pi_apply _)

lemma complexLin_meas (A : I → D → ℝ) : Measurable (complexLin A) :=
  measurable_pi_lambda _ fun _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_pi_apply _)

def realNormal (A : I → D → ℝ) := (law D).map (realLin A)
def complexNormal (A : I → D → ℝ) := (pairedLaw (law D)).map (complexLin A)
instance realNormal_prob (A : I → D → ℝ) : IsProbabilityMeasure (realNormal A) :=
  isProbabilityMeasure_map (realLin_meas A).aemeasurable

lemma linear_pair (A : I → D → ℝ) (x : Bool → D → ℝ) :
    complexLin A (pair x) = pair (fun b => realLin A (x b)) := by
  funext i
  simp only [complexLin,pair,realLin,Finset.sum_div,Complex.ofReal_sum,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

theorem paired_linear (A : I → D → ℝ) :
    pairedLaw (realNormal A) = complexNormal A := by
  have tr : MeasurePreserving (realLin A) (law D) (realNormal A) := ⟨realLin_meas A,rfl⟩
  have mp : MeasurePreserving (fun x : Bool → D → ℝ => fun b => realLin A (x b))
      (iid (law D) Bool) (iid (realNormal A) Bool) := measurePreserving_pi _ _ (fun _ => tr)
  rw [complexNormal,pairedLaw,pairedLaw,←mp.map_eq,Measure.map_map pair_meas mp.measurable,
    Measure.map_map (complexLin_meas _) pair_meas]
  congr 1
  funext x
  exact (linear_pair A x).symm

instance complexNormal_prob (A : I → D → ℝ) : IsProbabilityMeasure (complexNormal A) := by
  rw [←paired_linear]
  infer_instance

theorem covariance_to_complex (N : ℕ) (A : I → D → ℝ) :
    MeasurePreserving (fromReal N) (iid (realNormal A) (Fin N))
      (iid (complexNormal A) (Fin (N/2))) := by
  rw [←paired_linear]
  exact paired_samples N _

theorem complex_to_covariance (N : ℕ) (A : I → D → ℝ) :
    MeasurePreserving (fun z : Fin N → I → ℂ => fun j => realView (z j))
      (iid (complexNormal A) (Fin N)) (iid (realNormal A) (Fin N)) := by
  rw [←paired_linear]
  exact reverse_samples N _

#print axioms covariance_to_complex
#print axioms complex_to_covariance
end PriorCheck.Stat