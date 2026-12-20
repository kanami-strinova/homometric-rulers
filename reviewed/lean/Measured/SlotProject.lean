import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Sign

/-! Concrete complex row-slot cutoff projectors on order-|S| matrix tensors.
The definitions use the joint kernel of the forbidden subgroup sums directly.
Identifying that kernel with a sum of specified Young types is a separate step. -/
namespace PriorCheck.Slot

variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

abbrev Tensor (S D : Type) [Fintype S] [DecidableEq S] :=
  EuclideanSpace ℂ ((S → D) × (S → D))

def subgroupSlots (b : Finset S) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun p => ∀ i, i ∉ b → p i = i

def weight (alt : Bool) (p : Equiv.Perm S) : ℂ :=
  if alt then (((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℂ) else 1

noncomputable def test (alt : Bool) (b : Finset S) (f : Tensor S D) (u v : S → D) : ℂ :=
  ∑ p ∈ subgroupSlots b, weight alt p * f (u ∘ p, v)

noncomputable def cutoff (alt : Bool) (m : ℕ) (s : Finset S) : Submodule ℂ (Tensor S D) where
  carrier := {f | ∀ b ⊆ s, b.card = m + 1 → ∀ u v, test alt b f u v = 0}
  zero_mem' := by intro b _ _ u v; simp [test]
  add_mem' := by
    intro f g hf hg b hb hc u v
    simp only [test, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hf b hb hc u v) (hg b hb hc u v)).trans (add_zero _)
  smul_mem' := by
    intro c f hf b hb hc u v
    have h := congrArg (c * ·) (hf b hb hc u v)
    simpa only [test, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm c, mul_zero] using h

noncomputable def project (alt : Bool) (m : ℕ) (s : Finset S) (f : Tensor S D) :
    Tensor S D := (cutoff alt m s).orthogonalProjection f

variable (alt : Bool) (m : ℕ) {s t : Finset S} (f : Tensor S D)

theorem cut_mono (h : s ⊆ t) :
    cutoff alt m t ≤ (cutoff alt m s : Submodule ℂ (Tensor S D)) := by
  intro x hx b hb
  exact hx b (hb.trans h)

theorem project_mem (s : Finset S) : project alt m s f ∈ cutoff alt m s :=
  Submodule.coe_mem _

theorem project_of_mem (h : f ∈ cutoff alt m s) : project alt m s f = f :=
  (Submodule.orthogonalProjection_eq_self_iff).mpr h

theorem project_nested (h : s ⊆ t) :
    project alt m s (project alt m t f) = project alt m t f :=
  project_of_mem _ _ _ (cut_mono alt m h (project_mem alt m f t))

theorem project_small (h : s.card ≤ m) : project alt m s f = f := by
  apply project_of_mem
  intro b hb hc
  have := Finset.card_le_card hb
  omega

theorem project_norm (s : Finset S) : ‖project alt m s f‖ ≤ ‖f‖ := by
  let K : Submodule ℂ (Tensor S D) := cutoff alt m s
  exact (K.orthogonalProjection.le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right K.orthogonalProjection_norm_le (norm_nonneg f)).trans_eq (one_mul _))

#print axioms project_nested
#print axioms project_norm
end PriorCheck.Slot
