import ScatterDensity
import WishColumns
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
set_option maxHeartbeats 1000000

lemma vanish_weight {A : Mx I} (ha : A.PosDef) {g : (C → I → ℂ) → ℝ}
    (h : Vanish (law C A⁻¹) g) :
    Vanish volume (fun Z => kernel A Z * g Z) := by
  let d := ((π ^ Fintype.card I)⁻¹ * (A⁻¹).det.re⁻¹) ^ Fintype.card C
  have pd : 0 < d := by
    have v := det_posReal ha.inv
    unfold d
    positivity
  have eq : (fun Z => joint A⁻¹ Z * g Z) = fun Z => d * (kernel A Z * g Z) := by
    funext Z
    simp only [joint,density,weight,quad,prod_mul_distrib,
      Matrix.nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det _).mp ha.isUnit),
      prod_const,card_univ,kernel,d,mul_assoc,mul_pow]
  have hi := (integrable_withDensity_iff_integrable_smul'
    (μ:=volume) (g:=g) (joint_meas A⁻¹).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp h.1
  simp only [ENNReal.toReal_ofReal (joint_pos ha.inv _).le,smul_eq_mul,eq] at hi
  have z := h.2
  rw [law_integral ha.inv,eq,integral_const_mul] at z
  exact ⟨by simpa only [←mul_assoc,inv_mul_cancel₀ pd.ne',one_mul] using hi.const_mul d⁻¹,
    (mul_eq_zero.mp z).resolve_left pd.ne'⟩

/-- Completeness of polynomial statistics of the full Hermitian scatter
    for the actual normalized complex Gaussian product measures. -/
theorem wish_complete {P : Fn (Axis I)} (p : Poly P)
    (h : ∀ A : Mx I, A.PosDef → Vanish (law C A) (fun Z => P (scatter Z))) :
    ∀ A : Mx I, ∀ᵐ Z ∂law C A, P (scatter Z) = 0 := by
  intro A
  apply (withDensity_absolutelyContinuous volume _).ae_le
  exact complete_raw p (fun B hb => vanish_weight hb (h B⁻¹ hb.inv))

theorem wish_unique {P Q : Fn (Axis I)} (p : Poly P) (q : Poly Q)
    (h : ∀ A : Mx I, A.PosDef →
      Integrable (fun z => P (scatter z)) (law C A) ∧
      Integrable (fun z => Q (scatter z)) (law C A) ∧
      (∫ z, P (scatter z) ∂law C A) = ∫ z, Q (scatter z) ∂law C A) :
    ∀ A : Mx I, (fun z => P (scatter z)) =ᵐ[law C A] (fun z => Q (scatter z)) := by
  have e := wish_complete (C:=C) (Wick.sub_poly p q) (by
    intro A ha
    obtain ⟨a,b,c⟩ := h A ha
    exact ⟨a.sub b,by rw [integral_sub a b,c,sub_self]⟩)
  exact fun A => (e A).mono (fun _ hz => sub_eq_zero.mp hz)

#print axioms wish_complete
#print axioms wish_unique
end PriorCheck.Scatter