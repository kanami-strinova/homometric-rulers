import ConcreteSeries
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape

variable {I J K S : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype S]

def project (V : K → I → ℝ) (x : I → ℝ) : I → ℝ :=
  synth V (fun k => ∑ i, V k i * x i)

theorem coefficients {V : K → I → ℝ} (h : ortho V) (x : I → ℝ) (s : K) :
    ∑ i, V s i * project V x i = ∑ i, V s i * x i := by
  let c := fun k => ∑ i, V k i*x i
  change ∑ i, V s i * (∑ k, V k i * c k) = c s
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,h s,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

theorem idempotent {V : K → I → ℝ} (h : ortho V) (x : I → ℝ) :
    project V (project V x) = project V x := by
  exact congrArg (synth V) (funext (coefficients h x))

lemma rectangle (V : K → I → ℝ) (c : K → ℝ) (x : I → ℝ) :
    ∑ i, synth V c i * x i = ∑ k, c k * ∑ i, V k i * x i := by
  simp only [synth,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem proj_orth {V : K → I → ℝ} (h : ortho V) : finalOrthogonal (project V) := by
  intro x
  rw [show project V x = synth V (fun k => ∑ i, V k i * x i) from rfl]
  let c := fun k => ∑ i, V k i*x i
  change ∑ i, synth V c i * (x i - project V x i) = 0
  rw [rectangle V c (fun i => x i - project V x i)]
  simp only [mul_sub,sum_sub_distrib,coefficients h,sub_self,mul_zero,sum_const_zero]

def matrixProject (V : K → I × J → ℝ) (A : I → J → ℝ) (i : I) (j : J) :=
  project V (fun z => A z.1 z.2) (i,j)

theorem matrix_orth {V : K → I × J → ℝ} (h : ortho V) :
    orthogonal (matrixProject V) := by
  intro A
  have e := proj_orth h (fun z => A z.1 z.2)
  rw [Fintype.sum_prod_type] at e
  exact e

theorem pair_orth {V : K → I × J → ℝ} {W : S → I → ℝ} (hV : ortho V) (hW : ortho W) :
    orthogonal (matrixProject V) ∧ finalOrthogonal (project W) :=
  ⟨matrix_orth hV,proj_orth hW⟩

#print axioms idempotent
#print axioms pair_orth
end PriorCheck.Branch