import ScatterMatrix
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
set_option maxHeartbeats 1200000

def scatter (Z : C → I → ℂ) (a : Axis I) := ∑ c, cell (Z c) a
def radial (Z : C → I → ℂ) := Real.exp (-(∑ c, mass (Z c)))
def kernel (A : Matrix I I ℂ) (Z : C → I → ℂ) :=
  ∏ c, Real.exp (-(star (Z c) ⬝ᵥ A *ᵥ Z c).re)

omit [DecidableEq I] in
lemma scatter_meas : Measurable (scatter (C:=C) (I:=I)) := by
  apply measurable_pi_lambda
  intro a
  apply Finset.measurable_sum
  intro c _
  simp only [cell]
  have v : Continuous (fun z : C → I → ℂ => conj (z c a.1) * z c a.2.1) :=
    (Complex.continuous_conj.comp ((continuous_apply a.1).comp (continuous_apply c))).mul
      ((continuous_apply a.2.1).comp (continuous_apply c))
  split
  · exact (Complex.continuous_im.comp v).measurable
  · exact (Complex.continuous_re.comp v).measurable

lemma density_eq (θ : Axis I → ℝ) (Z : C → I → ℂ) :
    kernel (precision θ) Z = radial Z * Real.exp (dot θ (scatter Z)) := by
  have e : dot θ (scatter Z) = ∑ c, dot θ (cell (Z c)) := by
    simp only [dot,scatter,mul_sum]
    rw [sum_comm]
  simp only [kernel,quad_eq,← Real.exp_sum,sum_neg_distrib,sum_sub_distrib,
    radial,← Real.exp_add,e]
  congr 1
  ring

/-- The scatter need not have full rank. Local vanishing under all
    positive precisions forces zero under the raw data measure. -/
theorem complete_raw {μ : Measure (C → I → ℂ)} {P : Fn (Axis I)} (p : Poly P)
    (h : ∀ A : Matrix I I ℂ, A.PosDef →
      Vanish μ (fun Z => kernel A Z * P (scatter Z))) :
    ∀ᵐ Z ∂μ, P (scatter Z) = 0 := by
  have l : LocalZero μ scatter (fun Z => radial Z * P (scatter Z)) := by
    apply (precision_near (I:=I)).mono
    intro θ ht
    simpa only [density_eq,mul_right_comm (radial _) (Real.exp _)] using h _ ht
  have v := (l.poly scatter_meas p).base
  have eq := (integral_eq_zero_iff_of_nonneg
    (fun Z => show 0 ≤ radial Z * P (scatter Z) * P (scatter Z) from
      by rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)) v.1).mp v.2
  filter_upwards [eq] with Z hz
  change radial Z * P (scatter Z) * P (scatter Z) = 0 at hz
  rw [mul_assoc] at hz
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne')

#print axioms density_eq
#print axioms complete_raw
end PriorCheck.Scatter