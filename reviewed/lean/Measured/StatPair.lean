import StatSamples
open Finset MeasureTheory
noncomputable section
namespace PriorCheck.Stat
variable {I : Type} {N : ℕ}

def pair (x : Bool → I → ℝ) : I → ℂ :=
  fun i => ((x false i / Real.sqrt 2 : ℝ) : ℂ) +
    ((x true i / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

def realView (z : I → ℂ) : I → ℝ := fun i => Real.sqrt 2 * (z i).re

lemma pair_meas : Measurable (pair (I:=I)) := by
  unfold pair
  fun_prop

lemma realView_meas : Measurable (realView (I:=I)) := by
  unfold realView
  fun_prop

lemma realView_pair (x : Bool → I → ℝ) : realView (pair x) = x false := by
  funext i
  simp [realView,pair,mul_div_cancel₀, Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]

def pairedLaw (μ : Measure (I → ℝ)) := (iid μ Bool).map pair

instance pairedLaw_prob (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pairedLaw μ) :=
  isProbabilityMeasure_map pair_meas.aemeasurable

def slot (N : ℕ) (p : Fin (N/2) × Bool) : Fin N :=
  ⟨2*p.1.val + (if p.2 then 1 else 0),by split <;> omega⟩

lemma slot_inj (N : ℕ) : Function.Injective (slot N) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have e := congrArg Fin.val eq
  cases b <;> cases c <;> simp [slot] at e ⊢ <;> omega

def fromReal (N : ℕ) (x : Fin N → I → ℝ) : Fin (N/2) → I → ℂ :=
  fun j => pair (fun b => x (slot N (j,b)))

theorem paired_samples (N : ℕ) (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
    MeasurePreserving (fromReal N) (iid μ (Fin N)) (iid (pairedLaw μ) (Fin (N/2))) := by
  have u : MeasurePreserving pair (iid μ Bool) (pairedLaw μ) := ⟨pair_meas,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin (N/2) => iid μ Bool) (fun _ => pairedLaw μ)
    (f:=fun _ => pair) (fun _ => u)).comp (group_samples μ (slot N) (slot_inj N))

lemma real_marginal (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
    MeasurePreserving realView (pairedLaw μ) μ := by
  refine ⟨realView_meas,?_⟩
  rw [pairedLaw,Measure.map_map realView_meas pair_meas,
    show (realView ∘ pair (I:=I)) = (fun x => x false) by funext x; exact realView_pair x]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply false) hs]
  let t : Bool → Set (I → ℝ) := fun b => if b then Set.univ else s
  have eq : (fun x : Bool → I → ℝ => x false) ⁻¹' s = Set.univ.pi t := by ext; simp [t]
  rw [eq,iid,Measure.pi_pi]
  simp [t]

theorem reverse_samples (N : ℕ) (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Fin N → I → ℂ => fun j => realView (z j))
      (iid (pairedLaw μ) (Fin N)) (iid μ (Fin N)) :=
  measurePreserving_pi _ _ (fun _ => real_marginal μ)

#print axioms paired_samples
#print axioms reverse_samples
end PriorCheck.Stat