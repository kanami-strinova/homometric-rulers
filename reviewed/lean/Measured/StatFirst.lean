import StatCov
import StatScatter
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace PriorCheck.Stat
variable {I D : Type} [Fintype D] {N : ℕ}

lemma pick {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (l : Fin N) :
    MeasurePreserving (fun x : Fin N → Ω => x l) (iid μ (Fin N)) μ := by
  refine ⟨measurable_pi_apply _,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply l) hs]
  let t := fun j : Fin N => if j = l then s else Set.univ
  have e : (fun x : Fin N → Ω => x l) ⁻¹' s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = l <;> simp [t,hj,h]
    · intro h
      simpa [t] using h l
  rw [e,iid,Measure.pi_pi,prod_eq_single l]
  · simp [t]
  · intro j _ hj; simp [t,hj]
  · simp

lemma entry_mean (A : I → D → ℝ) (l : Fin N) (i j : I) :
    Integrable (fun x => x l i * x l j) (iid (realNormal A) (Fin N)) ∧
    (∫ x, x l i * x l j ∂iid (realNormal A) (Fin N)) = cov A i j := by
  have m : Measurable (fun y : I → ℝ => y i * y j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have u := pick (realNormal A) l
  refine ⟨(u.integrable_comp m.aestronglyMeasurable).mpr (real_covariance A i j).1,?_⟩
  have e := integral_map (μ:=iid (realNormal A) (Fin N)) u.measurable.aemeasurable m.aestronglyMeasurable
  rw [u.map_eq,(real_covariance A i j).2] at e
  exact e.symm

theorem scatter_mean (A : I → D → ℝ) (N : ℕ) (i j : I) :
    (∫ x, scatter x (i,j,false) ∂iid (realNormal A) (Fin N)) = ((N/2 : ℕ):ℝ)*cov A i j := by
  let f := fun (l : Fin (N/2)) (x : Fin N → I → ℝ) =>
    (x (slot N (l,false)) i * x (slot N (l,false)) j +
      x (slot N (l,true)) i * x (slot N (l,true)) j) / 2
  have eq (x : Fin N → I → ℝ) : scatter x (i,j,false) = ∑ l, f l x := by
    unfold scatter
    apply sum_congr rfl
    intro l _
    simp [fromReal,pair,Complex.mul_re,f]
    rw [div_mul_div_comm,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hi (l : Fin (N/2)) : Integrable (f l) (iid (realNormal A) (Fin N)) :=
    ((entry_mean A _ i j).1.add (entry_mean A _ i j).1).div_const _
  have t (l : Fin (N/2)) : (∫ x, f l x ∂iid (realNormal A) (Fin N)) = cov A i j := by
    unfold f
    rw [integral_div, integral_add (entry_mean A _ i j).1 (entry_mean A _ i j).1,
      (entry_mean A _ i j).2,(entry_mean A _ i j).2]
    ring
  simp_rw [eq]
  rw [integral_finset_sum _ (fun l _ => hi l)]
  simp [t]

#print axioms scatter_mean
end PriorCheck.Stat