import SpectrumForms
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Real responses restricted to the signed colour range. The vector
representatives are obtained from the real Riesz map by projection. -/
namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]
variable {a m : ℕ}

noncomputable def rieszReal (L : Tensor S D →ₗ[ℝ] ℝ) : Tensor S D :=
  letI := InnerProductSpace.rclikeToReal ℂ (Tensor S D)
  (InnerProductSpace.toDual ℝ (Tensor S D)).symm L.toContinuousLinearMap

theorem rieszReal_apply (L : Tensor S D →ₗ[ℝ] ℝ) (h : Tensor S D) :
    (⟪h,rieszReal L⟫_ℂ).re = L h := by
  letI := InnerProductSpace.rclikeToReal ℂ (Tensor S D)
  change ⟪h,rieszReal L⟫_ℝ = L h
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

noncomputable def signedCoeff (m : ℕ) (L : Tensor S D →ₗ[ℝ] ℝ) : Tensor S D :=
  (LinearMap.range (rawOp true m)).orthogonalProjection (rieszReal L)

theorem signedCoeff_mem (m : ℕ) (L : Tensor S D →ₗ[ℝ] ℝ) :
    signedCoeff m L ∈ LinearMap.range (rawOp true m) := Submodule.coe_mem _

theorem signedCoeff_apply (L : Tensor S D →ₗ[ℝ] ℝ) {h : Tensor S D}
    (hh : h ∈ LinearMap.range (rawOp true m)) :
    (⟪h,signedCoeff m L⟫_ℂ).re = L h := by
  let K := LinearMap.range (rawOp true m : Module.End ℂ (Tensor S D))
  have he : ⟪h,signedCoeff m L⟫_ℂ = ⟪h,rieszReal L⟫_ℂ :=
    K.inner_orthogonalProjection_eq_of_mem_left ⟨h,hh⟩ _
  rw [he,rieszReal_apply]

theorem signedCoeff_bound (hm : 0 < m) (ha : 0 < a) (L : Tensor S D →ₗ[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ h ∈ LinearMap.range (rawOp true m : Module.End ℂ (Tensor S D)),
      (L h)^2 ≤ B * (⟪h,applyKernel (gram a) h⟫_ℂ).re) :
    ‖signedCoeff m L‖^2 ≤ ((a:ℝ) + m)^Fintype.card S / (Fintype.card S).factorial * B := by
  have hf := signedCoeff_mem m L
  have he := signedCoeff_apply L hf
  rw [inner_self_eq_norm_sq_to_K] at he
  change (((‖signedCoeff m L‖:ℝ):ℂ)^2).re = _ at he
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at he
  have h := (hL _ hf).trans (mul_le_mul_of_nonneg_left (upper_form hm ha hf) hB)
  rw [← he,sq (‖signedCoeff m L‖^2),← mul_assoc,mul_comm B] at h
  by_cases hz : signedCoeff m L = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr hz) _)

variable {I : Type} [Fintype I]

theorem signedCoeff_sum (hm : 0 < m) (ha : 0 < a)
    (L : I → Tensor S D →ₗ[ℝ] ℝ) (B : I → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hL : ∀ i, ∀ h ∈ LinearMap.range (rawOp true m : Module.End ℂ (Tensor S D)),
      (L i h)^2 ≤ B i * (⟪h,applyKernel (gram a) h⟫_ℂ).re) :
    ∑ i, ‖signedCoeff m (L i)‖^2 ≤
      ((a:ℝ) + m)^Fintype.card S / (Fintype.card S).factorial * ∑ i, B i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => signedCoeff_bound hm ha _ (hB i) (hL i)

theorem signedCoeff_geometric (hm : 0 < m) (ha : 0 < a)
    (L : I → Tensor S D →ₗ[ℝ] ℝ) (B : I → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hL : ∀ i, ∀ h ∈ LinearMap.range (rawOp true m : Module.End ℂ (Tensor S D)),
      (L i h)^2 ≤ B i * (⟪h,applyKernel (gram a) h⟫_ℂ).re)
    (σ : ℝ) {n : ℝ} (hn : 0 < n) :
    (Fintype.card S).factorial * (σ^2/n)^Fintype.card S * (∑ i, ‖signedCoeff m (L i)‖^2) ≤
      (σ^2 * ((a:ℝ) + m)/n)^Fintype.card S * ∑ i, B i := by
  refine (mul_le_mul_of_nonneg_left (signedCoeff_sum hm ha L B hB hL) (by positivity :
    0 ≤ ((Fintype.card S).factorial:ℝ) * (σ^2/n)^Fintype.card S)).trans_eq ?_
  have hfac : ((Fintype.card S).factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow,div_pow,mul_pow]
  field_simp
  ring

/-- Specialization to the reverse coefficient bound at a = n with a
single response inequality on the entire signed range. -/
theorem signedCoeff_weighted (hm : 0 < m) (ha : 0 < a)
    (L : I → Tensor S D →ₗ[ℝ] ℝ) (B : I → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hL : ∀ i, ∀ h ∈ LinearMap.range (rawOp true m : Module.End ℂ (Tensor S D)),
      (L i h)^2 ≤ B i * (⟪h,applyKernel (gram a) h⟫_ℂ).re)
    {w R t : ℝ} (hw : 0 ≤ w) (hb : ∑ i, B i ≤ R^2 * (t^2)^Fintype.card S) :
    (Fintype.card S).factorial * (w/a)^Fintype.card S * (∑ i, ‖signedCoeff m (L i)‖^2) ≤
      R^2 * (t^2 * w * (1 + (m:ℝ)/a))^Fintype.card S := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have h := signedCoeff_geometric hm ha L B hB hL (Real.sqrt w) ha'
  rw [Real.sq_sqrt hw] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (w*((a:ℝ)+m)/a)^Fintype.card S)).trans_eq ?_)
  have he : w * ((a:ℝ) + m) / a = w * (1 + (m:ℝ)/a) := by
    field_simp
  rw [he,mul_pow (t^2*w),mul_pow (t^2),mul_pow w]
  ring

#print axioms signedCoeff_weighted
#print axioms signedCoeff_geometric
#print axioms signedCoeff_apply
#print axioms signedCoeff_sum
end PriorCheck.Slot
