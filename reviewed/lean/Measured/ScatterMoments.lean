import ScatterCone
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
set_option maxHeartbeats 1200000

def FiniteNear (C : Type) [Fintype C] (P : Fn (Axis I)) :=
  ∀ θ ∈ cone I, Integrable (fun Z : C → I → ℂ => kernel (precision θ) Z * P (scatter Z))

lemma joint_kernel {A : Mx I} (ha : A.PosDef) :
    ∃ d : ℝ, 0 < d ∧ ∀ Z : C → I → ℂ, joint A Z = d * kernel A⁻¹ Z := by
  refine ⟨((π ^ Fintype.card I)⁻¹ * A.det.re⁻¹) ^ Fintype.card C,?_,?_⟩
  · have v := det_posReal ha
    positivity
  intro Z
  simp only [joint,density,weight,quad,prod_mul_distrib,
    prod_const,card_univ,kernel,mul_pow]

lemma kernel_int (C : Type) [Fintype C] {θ : Param I} (h : θ ∈ cone I) :
    Integrable (kernel (C:=C) (precision θ)) := by
  have a : (precision θ).PosDef := h
  obtain ⟨d,p,e⟩ := joint_kernel (C:=C) a.inv
  have i := (joint_integrable C a.inv).const_mul d⁻¹
  simpa only [e,Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp a.isUnit),
    ← mul_assoc,inv_mul_cancel₀ p.ne',one_mul] using i

lemma FiniteNear.step {P : Fn (Axis I)} (g : FiniteNear C P) (i : Axis I) :
    FiniteNear C (fun x => P x * x i) := by
  intro θ hθ
  let u (t : ℝ) := t • (Pi.single i (1:ℝ) : Param I)
  have cv : Tendsto (fun t => θ + u t) (𝓝 0) (𝓝 θ) := by
    have a : Continuous (fun t => θ + u t) := by unfold u;fun_prop
    simpa [u] using a.tendsto 0
  let b := fun Z : C → I → ℂ => kernel (precision θ) Z * P (scatter Z)
  have sh : ∀ᶠ t in 𝓝 (0:ℝ), Integrable
      (fun Z : C → I → ℂ => b Z * Real.exp (t * scatter Z i)) := by
    filter_upwards [cv.eventually ((cone_open _).eventually_mem hθ)] with t ht
    have e (Z : C → I → ℂ) : dot (u t) (scatter Z) = t * scatter Z i := by
      simp [u,dot,Pi.single_apply,mul_ite,ite_mul]
    have v := g (θ+u t) ht
    simpa only [translate,e,b,mul_right_comm (kernel _ _) (Real.exp _)] using v
  obtain ⟨δ,hδ,q⟩ := Metric.eventually_nhds_iff.mp sh
  let a := δ/3
  have ha : 0 < a := by unfold a; positivity
  have r := q (y:=2*a) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)];unfold a;linarith)
  have l := q (y:= -(2*a)) (by
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by positivity)];unfold a;linarith)
  have z : Integrable (fun Z : C → I → ℂ => b Z * scatter Z i) := by
    refine Integrable.mono' ((r.abs.add l.abs).const_mul a⁻¹)
      ((g θ hθ).aestronglyMeasurable.mul ((measurable_pi_apply i).comp
        scatter_meas).aestronglyMeasurable) (ae_of_all _ fun Z => ?_)
    simpa only [zero_mul,Real.exp_zero,mul_one] using envelope ha
      (by simpa using ha : |(0:ℝ)| < a) (b Z) (scatter Z i)
  simpa only [b,mul_assoc] using z

lemma poly_finite (C : Type) [Fintype C] {P : Fn (Axis I)} (p : Poly P) :
    FiniteNear C P := by
  suffices ∀ Q, FiniteNear C Q → FiniteNear C (fun x => Q x * P x) by
    have u : FiniteNear (I:=I) C (fun _ => 1) := by
      intro θ h
      simpa only [mul_one] using kernel_int C h
    simpa only [one_mul] using this _ u
  induction p with
  | const c =>
    intro Q g θ h
    simpa only [mul_assoc] using (g θ h).mul_const c
  | coord i => exact fun Q g => g.step i
  | add _ _ a b =>
    intro Q g θ h
    simpa only [Pi.add_apply,mul_add] using (a Q g θ h).add (b Q g θ h)
  | mul _ _ a b =>
    intro Q g
    simpa only [mul_assoc] using b _ (a Q g)

theorem wish_poly_int (C : Type) [Fintype C] {A : Mx I} (ha : A.PosDef)
    {P : Fn (Axis I)} (p : Poly P) :
    Integrable (fun Z => P (scatter Z)) (law C A) := by
  apply (integrable_withDensity_iff_integrable_smul'
    (joint_meas A).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  obtain ⟨d,_,e⟩ := joint_kernel (C:=C) ha
  have h := poly_finite C p _ (cone_covers ha).1
  rw [decoded ha.inv.1] at h
  simp only [ENNReal.toReal_ofReal (joint_pos ha _).le,smul_eq_mul]
  simp only [e,mul_assoc]
  exact h.const_mul d

#print axioms poly_finite
#print axioms wish_poly_int
end PriorCheck.Scatter