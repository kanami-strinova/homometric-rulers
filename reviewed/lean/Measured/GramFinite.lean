import GramSpan
open scoped Topology InnerProductSpace ComplexConjugate
open Matrix Finset
noncomputable section
namespace PriorCheck.Slot
open Wish
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]


omit [DecidableEq D] in
theorem hermSpan_finite {f : Tensor S D} (h : f ∈ hermSpan S D) :
    ∃ (L : Type) (_ : Fintype L) (X : L → Mx D) (w : L → ℂ),
      (∀ l, (X l).IsHermitian) ∧ f = ∑ l, w l • purePower S (X l) := by
  classical
  obtain ⟨c,hc,hf⟩ := Submodule.mem_span_set.mp h
  have hs (l : ↥c.support) : ∃ H : Mx D, H.IsHermitian ∧ (l : Tensor S D) = purePower S H :=
    hc l.property
  choose X hx he using hs
  refine ⟨↥c.support, inferInstance,X,fun l => c l,hx,?_⟩
  simp_rw [← he]
  unfold Finsupp.sum at hf
  rw [← hf,← Finset.sum_attach]
  rfl

def symAverage (f : Tensor S D) :=
  ((Fintype.card (Equiv.Perm S) : ℂ)⁻¹) • ∑ p : Equiv.Perm S, move p f

omit [DecidableEq D] in
lemma symAverage_symmetric (f : Tensor S D) (p : Equiv.Perm S) :
    move p (symAverage f) = symAverage f := by
  let T : Tensor S D →ₗ[ℂ] Tensor S D :=
    { toFun := move p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change T (symAverage f) = symAverage f
  unfold symAverage
  rw [map_smul,map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ ?_
  intro q
  rfl

omit [DecidableEq D] in
lemma symAverage_gram (a : ℕ) {f g : Tensor S D}
    (hf : ∀ p, move p f = f) (hg : applyKernel (gram a) g = f) :
    applyKernel (gram a) (symAverage g) = f := by
  have hn : (Fintype.card (Equiv.Perm S) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold symAverage
  rw [map_smul,map_sum]
  simp only [← move_gram,hg,hf,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ hn _

omit [DecidableEq D] in
lemma symAverage_inner {f : Tensor S D} (hf : ∀ p, move p f = f) (g : Tensor S D) :
    ⟪f,symAverage g⟫_ℂ = ⟪f,g⟫_ℂ := by
  have hn : (Fintype.card (Equiv.Perm S) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he (p : Equiv.Perm S) : ⟪f,move p g⟫_ℂ = ⟪f,g⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
    refine Fintype.sum_equiv (bothPerm p) _ _ ?_
    intro x
    have hu : f (bothPerm p x) = f x := congrArg (fun v : Tensor S D => v x) (hf p)
    change g (bothPerm p x) * star (f x) = g (bothPerm p x) * star (f (bothPerm p x))
    rw [hu]
  simp only [symAverage,inner_smul_right,inner_sum,he,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn _

#print axioms hermSpan_finite
#print axioms symAverage_inner
#print axioms symAverage_gram
end PriorCheck.Slot