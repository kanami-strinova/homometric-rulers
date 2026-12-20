import SlotLocal

/-! Endomorphisms equivariant for all row permutations commute with every cutoff. -/
namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

def rowPerm (p : Equiv.Perm S) : Equiv.Perm (Index S D) where
  toFun x := (x.1 ∘ p,x.2)
  invFun x := (x.1 ∘ p.symm,x.2)
  left_inv x := by simp [Function.comp_def]
  right_inv x := by simp [Function.comp_def]

abbrev Kernel (S D : Type) := Index S D → Index S D → ℂ

def EquivariantRows (K : Kernel S D) : Prop :=
  ∀ (p : Equiv.Perm S) x y, K (rowPerm p x) (rowPerm p y) = K x y

noncomputable def applyKernel (K : Kernel S D) : Tensor S D →ₗ[ℂ] Tensor S D where
  toFun f := (WithLp.equiv 2 _).symm fun x => ∑ y, K x y * f y
  map_add' f g := by
    ext x
    change (∑ y, K x y * (f y + g y)) = (∑ y, K x y * f y) + ∑ y, K x y * g y
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    change (∑ y, K x y * (c * f y)) = c * ∑ y, K x y * f y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

def adj (K : Kernel S D) : Kernel S D := fun x y => star (K y x)

theorem kernel_adj (K : Kernel S D) (f g : Tensor S D) :
    ⟪applyKernel K f,g⟫_ℂ = ⟪f,applyKernel (adj K) g⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ x, g x * star (∑ y, K x y * f y)) =
    ∑ y, (∑ x, star (K x y) * g x) * star (f y)
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ac_rfl

variable (alt : Bool) (m : ℕ) {s : Finset S} {K : Kernel S D}

theorem kernel_mem (h : EquivariantRows K) {f : Tensor S D} (hf : f ∈ cutoff alt m s) :
    applyKernel K f ∈ cutoff alt m s := by
  intro b hb hc u v
  have hp (p : Equiv.Perm S) :
      applyKernel K f (u ∘ p,v) = ∑ y, K (u,v) y * f (rowPerm p y) := by
    symm
    refine Fintype.sum_equiv (rowPerm p) _ (fun y => K (rowPerm p (u,v)) y * f y) ?_
    intro y
    dsimp only
    rw [h p]
  unfold test
  simp_rw [hp,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← mul_zero (K (u,v) y), ← hf b hb hc y.1 y.2]
  unfold test
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _

theorem project_kernel (h : EquivariantRows K) (s : Finset S) (f : Tensor S D) :
    project alt m s (applyKernel K f) = applyKernel K (project alt m s f) := by
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (kernel_mem alt m h (project_mem alt m f s)) ?_
  intro g hg
  have h' : EquivariantRows (adj K) := fun p x y => congrArg star (h p y x)
  rw [← map_sub,kernel_adj]
  exact (cutoff alt m s).orthogonalProjection_inner_eq_zero f _ (kernel_mem alt m h' hg)

/-- Tensor powers of X ↦ A X B in coordinates. -/
noncomputable def both (A B : D → D → ℂ) : Kernel S D :=
  fun x y => (∏ i, A (x.1 i) (y.1 i)) * ∏ i, B (y.2 i) (x.2 i)

omit [DecidableEq S] [Fintype D] in
theorem both_equivariant (A B : D → D → ℂ) : EquivariantRows (both A B : Kernel S D) := by
  intro p x y
  unfold both
  apply congrArg (· * ∏ i, B (y.2 i) (x.2 i))
  exact Fintype.prod_equiv p _ _ fun _ => rfl

theorem project_both (A B : D → D → ℂ) (s : Finset S) (f : Tensor S D) :
    project alt m s (applyKernel (both A B) f) = applyKernel (both A B) (project alt m s f) :=
  project_kernel _ _ (both_equivariant A B) s f

#print axioms project_both
#print axioms project_kernel
end PriorCheck.Slot
