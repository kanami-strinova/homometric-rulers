import SlotKernel

/-! The normalized row-permutation sum with fixed-colouring weights.
No analytic identification with a likelihood coefficient is used. -/
namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

def conjugate (p : Equiv.Perm S) : Equiv.Perm (Equiv.Perm S) where
  toFun q := p⁻¹ * q * p
  invFun q := p * q * p⁻¹
  left_inv q := by simp [mul_assoc]
  right_inv q := by simp [mul_assoc]

def changeLabels (p : Equiv.Perm S) (a : ℕ) : Equiv.Perm (S → Fin a) where
  toFun c := c ∘ p
  invFun c := c ∘ p.symm
  left_inv c := by simp [Function.comp_def]
  right_inv c := by simp [Function.comp_def]

noncomputable def colouring (a : ℕ) (q : Equiv.Perm S) : ℂ :=
  ∑ c : S → Fin a, if c ∘ q = c then (1:ℂ) else 0

theorem colouring_conj (a : ℕ) (p q : Equiv.Perm S) :
    colouring a (conjugate p q) = colouring a q := by
  symm
  unfold colouring
  refine Fintype.sum_equiv (changeLabels p a) _ _ ?_
  intro c
  have he : changeLabels p a c ∘ conjugate p q = changeLabels p a (c ∘ q) := by
    funext i
    change c (p (p⁻¹ (q (p i)))) = c (q (p i))
    simp
  simp only [he, Equiv.apply_eq_iff_eq]

omit [Fintype D] [Fintype S] [DecidableEq S] in
theorem row_conj (p q : Equiv.Perm S) (x : Index S D) :
    rowPerm (conjugate p q) (rowPerm p x) = rowPerm p (rowPerm q x) := by
  apply Prod.ext
  · funext i
    change x.1 (p (p⁻¹ (q (p i)))) = x.1 (q (p i))
    simp
  · rfl

open scoped Classical in
noncomputable def gram (a : ℕ) : Kernel S D := fun x y =>
  ((Fintype.card S).factorial : ℂ)⁻¹ * ∑ q : Equiv.Perm S,
    if rowPerm q x = y then colouring a q else 0

omit [Fintype D] in
theorem gram_equivariant (a : ℕ) : EquivariantRows (gram a : Kernel S D) := by
  classical
  intro p x y
  unfold gram
  congr 1
  symm
  refine Fintype.sum_equiv (conjugate p) _ _ ?_
  intro q
  simp only [row_conj, Equiv.apply_eq_iff_eq, colouring_conj]

theorem project_gram (alt : Bool) (m a : ℕ) (s : Finset S) (f : Tensor S D) :
    project alt m s (applyKernel (gram a) f) = applyKernel (gram a) (project alt m s f) :=
  project_kernel _ _ (gram_equivariant a) s f

theorem gram_apply (a : ℕ) (f : Tensor S D) (x : Index S D) :
    applyKernel (gram a) f x = ((Fintype.card S).factorial : ℂ)⁻¹ *
      ∑ q : Equiv.Perm S, colouring a q * f (rowPerm q x) := by
  classical
  change (∑ y, gram a x y * f y) = _
  unfold gram
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

#print axioms gram_apply
#print axioms project_gram
end PriorCheck.Slot
