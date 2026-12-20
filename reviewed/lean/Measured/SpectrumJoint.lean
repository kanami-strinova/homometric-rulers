import SpectrumJucys
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

namespace PriorCheck.Slot
open Module.End
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]

def before (i : S) := Finset.univ.filter fun j => j < i

omit [Fintype D] in
theorem mem_before {i j : S} : j ∈ before i ↔ j < i := by simp [before]

theorem chain_commute {i j : S} (h : i < j) :
    Commute (jucys i (before i) : Module.End ℂ (Tensor S D)) (jucys j (before j)) :=
  jucys_commute (fun hj => (lt_irrefl j) (mem_before.mp hj)) (mem_before.mpr h)
    (fun _ hx => mem_before.mpr (lt_trans (mem_before.mp hx) h))

noncomputable def joint (χ : S → ℂ) : Submodule ℂ (Tensor S D) :=
  ⨅ i, eigenspace (jucys i (before i)) (χ i)

theorem chain_complete :
    (⨆ χ : S → ℂ, (joint χ : Submodule ℂ (Tensor S D))) = ⊤ := by
  unfold joint
  apply LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
  · exact fun i => jucys_symmetric i _
  · intro i j h
    rcases lt_or_gt_of_ne h with e | e
    · exact chain_commute e
    · exact (chain_commute e).symm

theorem chain_real {χ : S → ℂ} {f : Tensor S D} (hf : f ∈ joint χ) (hn : f ≠ 0) (i : S) :
    jucys i (before i) f = ((χ i).re : ℂ) • f := by
  have hi : f ∈ eigenspace (jucys i (before i)) (χ i) := (Submodule.mem_iInf _).mp hf i
  have hc := (jucys_symmetric i (before i)).conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector ⟨hi,hn⟩)
  have e : ((χ i).re : ℂ) = χ i := Complex.conj_eq_iff_re.mp hc
  rw [e]
  exact mem_eigenspace_iff.mp hi

#print axioms chain_complete
#print axioms chain_real
end PriorCheck.Slot
