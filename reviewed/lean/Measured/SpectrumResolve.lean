import SpectrumInclusion

/-! Orthogonal resolution of the whole retained subspace. -/
namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {a m : ℕ} {alt : Bool}

abbrev Kept (S : Type) [Fintype S] (alt : Bool) (m : ℕ) :=
  {χ : S → ℂ // keeps alt m χ}

theorem resolve_range (hm : 0 < m) {f : Tensor S D} (hf : f ∈ LinearMap.range (rawOp alt m)) :
    ∃ (s : Finset (Kept S alt m)) (u : Kept S alt m → Tensor S D),
      (∀ i, u i ∈ joint i.val) ∧ (∀ i ∈ s, u i ≠ 0) ∧ (∑ i ∈ s, u i) = f := by
  classical
  rw [range_joint alt hm, iSup_subtype'] at hf
  obtain ⟨u,hu,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hf
  exact ⟨u.support,u,hu,fun _ h => Finsupp.mem_support_iff.mp h,he⟩

theorem joint_ortho {χ ψ : S → ℂ} (hne : χ ≠ ψ) {f g : Tensor S D}
    (hf : f ∈ joint χ) (hg : g ∈ joint ψ) : ⟪f,g⟫_ℂ = 0 := by
  have h := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
    (fun i : S => (jucys_symmetric i (before i) : (jucys i (before i) :
      Module.End ℂ (Tensor S D)).IsSymmetric))
  exact h hne ⟨f,hf⟩ ⟨g,hg⟩

theorem split_inner (s : Finset (Kept S alt m)) {u : Kept S alt m → Tensor S D}
    (hu : ∀ i, u i ∈ joint i.val) (v : Kept S alt m → ℝ) :
    (⟪∑ i ∈ s, u i, ∑ i ∈ s, (v i : ℂ) • u i⟫_ℂ).re =
      ∑ i ∈ s, v i * ‖u i‖^2 := by
  classical
  rw [inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_smul_right,sum_inner,Finset.sum_eq_single_of_mem i hi]
  · rw [inner_self_eq_norm_sq_to_K]
    change ((v i:ℂ) * ((‖u i‖:ℝ):ℂ)^2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro j _ hji
    exact joint_ortho (fun h => hji (Subtype.ext h)) (hu j) (hu i)

theorem split_norm (s : Finset (Kept S alt m)) {u : Kept S alt m → Tensor S D}
    (hu : ∀ i, u i ∈ joint i.val) :
    ‖∑ i ∈ s, u i‖^2 = ∑ i ∈ s, ‖u i‖^2 := by
  have h := split_inner s hu (fun _ => 1)
  simp only [Complex.ofReal_one,one_smul,one_mul,inner_self_eq_norm_sq_to_K] at h
  change (((‖∑ i ∈ s, u i‖:ℝ):ℂ)^2).re = _ at h
  rwa [← Complex.ofReal_pow,Complex.ofReal_re] at h

#print axioms resolve_range
#print axioms split_norm
end PriorCheck.Slot
