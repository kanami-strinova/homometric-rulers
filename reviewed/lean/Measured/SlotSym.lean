import SlotGram

namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

def bothPerm (p : Equiv.Perm S) : Equiv.Perm (Index S D) where
  toFun x := (x.1 ∘ p,x.2 ∘ p)
  invFun x := (x.1 ∘ p.symm,x.2 ∘ p.symm)
  left_inv x := by simp [Function.comp_def]
  right_inv x := by simp [Function.comp_def]

noncomputable def move (p : Equiv.Perm S) (f : Tensor S D) : Tensor S D :=
  (WithLp.equiv 2 _).symm fun x => f (bothPerm p x)

omit [Fintype D] in
theorem conj_weight (alt : Bool) (p q : Equiv.Perm S) :
    weight alt (conjugate p q) = weight alt q := by
  change weight alt (p⁻¹ * q * p) = _
  have h : Equiv.Perm.sign (p⁻¹ * q * p) = Equiv.Perm.sign q := by
    rw [map_mul,map_mul,map_inv,mul_comm _ (Equiv.Perm.sign q), mul_assoc, inv_mul_cancel, mul_one]
  unfold weight
  rw [h]

omit [Fintype D] in
theorem conj_slots (b : Finset S) (p q : Equiv.Perm S) :
    q ∈ subgroupSlots b ↔ conjugate p q ∈ subgroupSlots (b.map p.symm.toEmbedding) := by
  simp only [subgroupSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    change p.symm (q (p i)) = i
    have hn : p i ∉ b := fun he => hi (Finset.mem_map.mpr ⟨_,he,p.symm_apply_apply i⟩)
    rw [h _ hn,p.symm_apply_apply]
  · intro h i hi
    have hn : p.symm i ∉ b.map p.symm.toEmbedding := by simpa using hi
    have he := h _ hn
    change p.symm (q (p (p.symm i))) = p.symm i at he
    simpa using p.symm.injective he

variable (alt : Bool) (m : ℕ)
theorem move_mem (p : Equiv.Perm S) {f : Tensor S D}
    (hf : f ∈ cutoff alt m Finset.univ) : move p f ∈ cutoff alt m Finset.univ := by
  intro b _ hc u v
  rw [← hf (b.map p.symm.toEmbedding) (Finset.subset_univ _) (by simpa using hc) (u ∘ p) (v ∘ p)]
  unfold test
  refine Finset.sum_equiv (conjugate p) (conj_slots b p) ?_
  intro q _
  rw [conj_weight]
  have hh : (u ∘ p) ∘ conjugate p q = (u ∘ q) ∘ p := by
    funext i
    change u (p (p⁻¹ (q (p i)))) = u (q (p i))
    simp
  rw [hh]
  rfl

theorem move_project (p : Equiv.Perm S) (f : Tensor S D) :
    project alt m Finset.univ (move p f) = move p (project alt m Finset.univ f) := by
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (move_mem alt m p (project_mem alt m f _)) ?_
  intro g hg
  rw [← (cutoff alt m Finset.univ).orthogonalProjection_inner_eq_zero f _
    (move_mem alt m p.symm hg)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  refine Fintype.sum_equiv (bothPerm p) _ _ ?_
  intro x
  have he : bothPerm p.symm (bothPerm p x) = x := (bothPerm p).symm_apply_apply x
  change g x * _ = g (bothPerm p.symm (bothPerm p x)) * _
  rw [he]
  rfl

theorem symmetric_project (f : Tensor S D) (hf : ∀ p, move p f = f) (p : Equiv.Perm S) :
    move p (project alt m Finset.univ f) = project alt m Finset.univ f := by
  rw [← move_project, hf]

omit [Fintype D] in
theorem power_symmetric (W : D → D → ℂ) (p : Equiv.Perm S) :
    move p (purePower S W) = purePower S W := by
  ext x
  change (∏ i, W (x.1 (p i)) (x.2 (p i))) = ∏ i, W (x.1 i) (x.2 i)
  exact Fintype.prod_equiv p _ _ fun _ => rfl

#print axioms symmetric_project
#print axioms power_symmetric
#print axioms move_project
end PriorCheck.Slot
