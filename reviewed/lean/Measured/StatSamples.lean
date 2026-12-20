import NormalMeasure
open Finset MeasureTheory
noncomputable section
namespace PriorCheck.Stat
variable {Ω J K L : Type} [MeasurableSpace Ω] [Fintype J] [Fintype K] [Fintype L]

abbrev iid (μ : Measure Ω) (J : Type) [Fintype J] :=
  Measure.pi (fun _ : J => μ)

theorem restrict_samples (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : J → K) (he : Function.Injective e) :
    MeasurePreserving (fun x : K → Ω => fun j => x (e j)) (iid μ K) (iid μ J) := by
  have m : Measurable (fun x : K → Ω => fun j => x (e j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  refine ⟨m, (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  let t := Function.extend e s (fun _ => Set.univ)
  have eq : (fun x : K → Ω => fun j => x (e j)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h k
      by_cases hk : k ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hk
        rw [show t (e j) = s j from he.extend_apply _ _ _]
        exact h j
      · rw [show t k = Set.univ from Function.extend_apply' _ _ k hk]
        exact Set.mem_univ _
    · intro h j
      rw [← show t (e j) = s j from he.extend_apply _ _ _]
      exact h _
  rw [eq, iid, Measure.pi_pi]
  symm
  apply Fintype.prod_of_injective e he
  · intro k hk
    rw [show t k = Set.univ from Function.extend_apply' _ _ k hk,measure_univ]
  · intro j
    rw [show t (e j) = s j from he.extend_apply _ _ _]

theorem flatten_samples (μ : Measure Ω) [IsProbabilityMeasure μ] (J K : Type)
    [Fintype J] [Fintype K] :
    MeasurePreserving (fun x : J → K → Ω => fun jk : J × K => x jk.1 jk.2)
      (iid (iid μ K) J) (iid μ (J × K)) := by
  have m : Measurable (fun x : J → K → Ω => fun jk : J × K => x jk.1 jk.2) :=
    measurable_pi_lambda _ (fun jk => (measurable_pi_apply _).comp (measurable_pi_apply _))
  refine ⟨m,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have eq : (fun x : J → K → Ω => fun jk : J × K => x jk.1 jk.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => Set.univ.pi (fun k => s (j,k))) := by
    ext x
    simp [Prod.forall]
  rw [eq,iid,Measure.pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => Measure.pi_pi _ _

theorem group_samples (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : J × K → L) (he : Function.Injective e) :
    MeasurePreserving (fun x : L → Ω => fun j k => x (e (j,k)))
      (iid μ L) (iid (iid μ K) J) := by
  have mc : Measurable (fun x : J × K → Ω => fun j k => x (j,k)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun k => measurable_pi_apply _))
  have u : MeasurePreserving (fun x : J × K → Ω => fun j k => x (j,k))
      (iid μ (J × K)) (iid (iid μ K) J) := by
    refine ⟨mc,?_⟩
    rw [← (flatten_samples μ J K).map_eq,Measure.map_map mc (flatten_samples μ J K).measurable]
    exact Measure.map_id
  exact u.comp (restrict_samples μ e he)

#print axioms group_samples
end PriorCheck.Stat