import SlotSym
import WishIntegral
import Mathlib.Algebra.Polynomial.Roots
open scoped Topology InnerProductSpace ComplexConjugate
open Matrix Finset
noncomputable section
namespace PriorCheck.Slot
open Wish
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

omit [DecidableEq D] [Fintype D] in
lemma hermitian_decomp (W : Mx D) :
    ∃ A B : Mx D, A.IsHermitian ∧ B.IsHermitian ∧ W = A + Complex.I • B := by
  let A := (2 : ℂ)⁻¹ • (W + Wᴴ)
  let B := ((-Complex.I) / 2) • (W - Wᴴ)
  refine ⟨A,B,?_,?_,?_⟩
  · unfold IsHermitian A
    rw [conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,add_comm Wᴴ,
        star_inv₀,star_ofNat]
  · unfold IsHermitian B
    rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,star_div₀,star_ofNat,
      star_neg,Complex.star_def,Complex.conj_I,neg_neg,← neg_sub W,smul_neg,neg_div,neg_smul]
  · unfold A B
    rw [smul_smul,mul_div_assoc',mul_neg,Complex.I_mul_I,neg_neg]
    ext i j : 1
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
    ring

omit [DecidableEq D] [Fintype D] in
lemma hermitian_real_line {A B : Mx D} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (r : ℝ) : (A + (r : ℂ) • B).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_add,conjTranspose_smul,ha.eq,hb.eq,Complex.star_def,Complex.conj_ofReal]

def hermSpan (S D : Type) [Fintype S] [DecidableEq S] [Fintype D] :
    Submodule ℂ (Tensor S D) :=
  Submodule.span ℂ {v | ∃ H : Mx D, H.IsHermitian ∧ v = purePower S H}

omit [DecidableEq D] in
theorem hermSpan_power (S : Type) [Fintype S] [DecidableEq S] (W : Mx D) :
    purePower S W ∈ hermSpan S D := by
  rw [← Submodule.orthogonal_orthogonal (hermSpan S D),Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨A,B,ha,hb,rfl⟩ := hermitian_decomp W
  let p : Polynomial ℂ := ∑ x : Index S D,
      (∏ i, (Polynomial.C (A (x.1 i) (x.2 i)) +
        Polynomial.X * Polynomial.C (B (x.1 i) (x.2 i)))) * Polynomial.C (star (v x))
  have he (z : ℂ) : p.eval z = ⟪v,purePower S (A + z • B)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change p.eval z = ∑ x : Index S D, (∏ i, (A + z • B) (x.1 i) (x.2 i)) * star (v x)
    simp only [p,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_prod,
      Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,add_apply,smul_apply,smul_eq_mul]
  rw [← he]
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro z ⟨r,rfl⟩
    rw [Set.mem_setOf_eq,Polynomial.IsRoot,he]
    exact (Submodule.mem_orthogonal' _ v).mp hv _ (Submodule.subset_span
      ⟨_,hermitian_real_line ha hb r,rfl⟩)
  rw [hp,Polynomial.eval_zero]

#print axioms hermSpan_power
end PriorCheck.Slot