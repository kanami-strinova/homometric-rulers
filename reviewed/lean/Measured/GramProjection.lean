import GramPreimage

open scoped InnerProductSpace
noncomputable section
namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]

def symProj : Tensor S D →ₗ[ℂ] Tensor S D :=
  (hermSpan S D).subtype.comp (hermSpan S D).orthogonalProjection.toLinearMap

lemma symProj_mem (v : Tensor S D) : symProj v ∈ hermSpan S D :=
  ((hermSpan S D).orthogonalProjection v).property

lemma symProj_fix {v : Tensor S D} (hv : v ∈ hermSpan S D) : symProj v = v :=
  congrArg (fun x : hermSpan S D => (x : Tensor S D))
    (Submodule.orthogonalProjection_mem_subspace_eq_self (K:=hermSpan S D) ⟨v,hv⟩)

lemma inner_symProj {u : Tensor S D} (hu : u ∈ hermSpan S D) (v : Tensor S D) :
    ⟪u,symProj v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have h : v - symProj v ∈ (hermSpan S D)ᗮ :=
    Submodule.sub_orthogonalProjection_mem_orthogonal v
  exact (sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans
    ((Submodule.mem_orthogonal _ _).mp h u hu))).symm

lemma symProj_inner {u : Tensor S D} (hu : u ∈ hermSpan S D) (v : Tensor S D) :
    ⟪symProj v,u⟫_ℂ = ⟪v,u⟫_ℂ := by
  rw [← inner_conj_symm,inner_symProj hu,inner_conj_symm]

lemma symProj_average (v : Tensor S D) : symProj v = symAverage v := by
  classical
  have he : symProj v - symAverage v ∈ hermSpan S D :=
    (hermSpan S D).sub_mem (symProj_mem v)
      (hermSpan_of_symmetric (symAverage_symmetric v))
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [inner_sub_right,inner_symProj he,symAverage_inner (symmetric_of_hermSpan he),sub_self]

lemma symProj_gram (a : ℕ) (v : Tensor S D) :
    symProj (applyKernel (gram a) v) = applyKernel (gram a) (symProj v) := by
  rw [symProj_average,symProj_average]
  simp only [symAverage,move_gram,map_smul,map_sum]

theorem symProj_split (a : ℕ) (v : Tensor S D) :
    ⟪v,applyKernel (gram a) v⟫_ℂ =
      ⟪symProj v,applyKernel (gram a) (symProj v)⟫_ℂ +
      ⟪v - symProj v,applyKernel (gram a) (v - symProj v)⟫_ℂ := by
  rw [map_sub,← symProj_gram,inner_sub_left,inner_sub_right,inner_sub_right,
    ← inner_symProj (symProj_mem v) (applyKernel (gram a) v),symProj_inner (symProj_mem _)]
  ring

end PriorCheck.Slot

namespace PriorCheck.Slot
theorem symProj_energy {S D : Type} [Fintype S] [Fintype D] [r : LinearOrder S]
    [q : DecidableEq S] (a : ℕ) (v : Tensor S D) :
    (⟪symProj v, applyKernel (gram a) (symProj v)⟫_ℂ).re ≤
      (⟪v,applyKernel (gram a) v⟫_ℂ).re := by
  have h : q = r.toDecidableEq := Subsingleton.elim _ _
  subst q
  rw [symProj_split a v,Complex.add_re]
  exact le_add_of_nonneg_right (gram_pos a _)

#print axioms symProj_split
#print axioms symProj_energy
end PriorCheck.Slot