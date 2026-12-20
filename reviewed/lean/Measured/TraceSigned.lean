import TraceLinear
import SpectrumDual
open Finset Classical Matrix
open scoped InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open Slot
variable {S D J : Type} [Fintype S] [Fintype D] [Fintype J]
set_option maxHeartbeats 800000

def signed [DecidableEq S] (m : ℕ) (h : Tensor S D) := ∃ v, raw true m univ v = h

theorem signed_map [r : LinearOrder S] [q : DecidableEq S] {m a : ℕ} (hm : 0 < m)
    (ha : 0 < a) (L : J → Tensor S D →ₗ[ℝ] ℝ) (B : J → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hL : ∀ i h, (L i h)^2 ≤ B i * (⟪h,applyKernel (Slot.gram a) h⟫_ℂ).re)
    (A : Tensor S D →ₗ[ℝ] Tensor S D) (hA : ∀ h, signed m h → signed m (A h))
    {t : ℝ} (ht : ∀ h, signed m h → ‖A h‖ ≤ t^Fintype.card S * ‖h‖) :
    ∃ b : J → Tensor S D, (∀ i, signed m (b i)) ∧
      (∀ i h, signed m h → (⟪h,b i⟫_ℂ).re = L i (A h)) ∧
      ∀ w : ℝ, 0 ≤ w → (Fintype.card S).factorial * (w/a)^Fintype.card S *
        (∑ i, ‖b i‖^2) ≤ (t^2 * w * (1+(m:ℝ)/a))^Fintype.card S * ∑ i, B i := by
  have h : q = r.toDecidableEq := Subsingleton.elim _ _
  subst q
  let c := ((a:ℝ)+m)^Fintype.card S / (Fintype.card S).factorial
  let b := fun i => signedCoeff m ((L i).comp A)
  have e (i : J) (v : Tensor S D) (hv : signed m v) :
      (⟪v,b i⟫_ℂ).re = L i (A v) := signedCoeff_apply _ hv
  have mem (i : J) : signed m (b i) := signedCoeff_mem _ _
  refine ⟨b,mem,e,?_⟩
  have bd (i : J) : ‖b i‖^2 ≤ c * (t^2)^Fintype.card S * B i := by
    have u : (⟪b i,b i⟫_ℂ).re = ‖b i‖^2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖b i‖:ℝ):ℂ)^2).re = _
      rw [←Complex.ofReal_pow,Complex.ofReal_re]
    have s := hL i (A (b i))
    have p : 0 ≤ c := by unfold c; positivity
    have z := (upper_form hm ha (hA _ (mem i))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht _ (mem i)) 2) p)
    have k := s.trans (mul_le_mul_of_nonneg_left z (hB i))
    rw [←e i _ (mem i),u,mul_pow,←pow_mul t,mul_comm (Fintype.card S) 2,pow_mul] at k
    by_cases hz : b i = 0
    · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (hB i)
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hz) 2)
    exact (sq _).symm.le.trans (k.trans_eq (by unfold c; ring))
  intro w hw
  have h0 := sum_le_sum (fun i (_ : i ∈ univ) => bd i)
  rw [←mul_sum] at h0
  refine (mul_le_mul_of_nonneg_left h0 (by positivity :
    0 ≤ ((Fintype.card S).factorial:ℝ) * (w/a)^Fintype.card S)).trans_eq ?_
  have ha' : (a:ℝ) ≠ 0 := by positivity
  have z : w / a * ((a:ℝ)+m) = w * (1 + (m:ℝ)/a) := by field_simp
  have z' := congrArg (· ^ Fintype.card S) z
  dsimp only at z'
  rw [mul_pow,mul_pow] at z'
  have hf : ((Fintype.card S).factorial:ℝ) ≠ 0 := by positivity
  unfold c
  rw [mul_pow (t^2*w),mul_pow (t^2)]
  calc
    _ = ((w / a)^Fintype.card S * ((a:ℝ)+m)^Fintype.card S) * (t^2)^Fintype.card S * ∑ i, B i := by
      field_simp only [hf]
      ring
    _ = _ := by rw [z']; ring

#print axioms signed_map
end PriorCheck.TraceGram
