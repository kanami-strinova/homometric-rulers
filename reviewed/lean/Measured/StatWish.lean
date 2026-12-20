import StatDensity
import StatCov
import WishPush
open Finset MeasureTheory Matrix
open scoped ENNReal ComplexOrder
noncomputable section
namespace PriorCheck.Stat
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev embed (A : Matrix I I ℝ) : Wish.Mx I := Complex.ofRealHom.mapMatrix A

theorem paired_Wish {A : Matrix I I ℝ} (h : IsUnit A) :
    pairedLaw (realNormal A) = Wish.oneLaw (embed A * (embed A)ᴴ) := by
  rw [paired_linear,complexNormal,paired_density]
  exact Wish.oneLaw_map (h.map Complex.ofRealHom.mapMatrix)

variable {S : Matrix I I ℝ}

def factor (h : S.PosDef) := h.posSemidef.sqrt

lemma factor_square (h : S.PosDef) : factor h * (factor h)ᴴ = S := by
  rw [show (factor h)ᴴ = factor h from h.posSemidef.posSemidef_sqrt.1]
  exact h.posSemidef.sqrt_mul_self

lemma factor_unit (h : S.PosDef) : IsUnit (factor h) := by
  have hu := (isUnit_iff_isUnit_det _).mp h.isUnit
  rw [← factor_square h,det_mul] at hu
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hu)

lemma factor_embed (h : S.PosDef) : embed (factor h) * (embed (factor h))ᴴ = embed S := by
  have e : (embed (factor h))ᴴ = embed (factor h)ᴴ := by
    ext i j
    simp [embed]
  rw [e]
  exact (map_mul Complex.ofRealHom.mapMatrix (factor h) (factor h)ᴴ).symm.trans
    (congrArg embed (factor_square h))

theorem paired_covariance (h : S.PosDef) :
    pairedLaw (realNormal (factor h)) = Wish.oneLaw (embed S) := by
  rw [paired_Wish (factor_unit h),factor_embed h]

theorem covariance_factor (h : S.PosDef) (i j : I) :
    (∫ x, x i * x j ∂realNormal (factor h)) = S i j := by
  rw [(real_covariance _ _ _).2]
  have u := congrArg (fun M : Matrix I I ℝ => M i j) (factor_square h)
  simpa [Matrix.mul_apply,cov] using u

theorem embedded_pos (h : S.PosDef) : (embed S).PosDef := by
  rw [←factor_embed h]
  exact Wish.cov_pos ((factor_unit h).map Complex.ofRealHom.mapMatrix)

theorem pair_forward (h : S.PosDef) (N : ℕ) :
    MeasurePreserving (fromReal N) (iid (realNormal (factor h)) (Fin N))
      (Wish.law (Fin (N/2)) (embed S)) := by
  rw [Wish.law_iid _ (embedded_pos h),←paired_covariance h]
  exact paired_samples N _

theorem pair_reverse (h : S.PosDef) (N : ℕ) :
    MeasurePreserving (fun z : Fin N → I → ℂ => fun j => realView (z j))
      (Wish.law (Fin N) (embed S)) (iid (realNormal (factor h)) (Fin N)) := by
  rw [Wish.law_iid _ (embedded_pos h),←paired_covariance h]
  exact reverse_samples N _

#print axioms paired_covariance
#print axioms covariance_factor
#print axioms pair_forward
#print axioms pair_reverse
end PriorCheck.Stat