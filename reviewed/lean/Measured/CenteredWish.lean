import ScatterMoments
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I C J : Type} [Fintype I] [Fintype C] [DecidableEq I]
set_option maxHeartbeats 1200000

def covariance (θ : Param I) := (precision θ)⁻¹

lemma at_identity : covariance (0 : Param I) = 1 := by
  have e : rawB (0 : Param I) = 0 := by ext; simp [rawB]
  simp [covariance,precision,e]

lemma cov_cont {θ : Param I} (h : θ ∈ cone I) : ContinuousAt covariance θ := by
  have cv : Continuous (rawB (I:=I)) := by
    apply continuous_matrix
    intro i j
    simp only [rawB,of_apply]
    fun_prop
  have pc : Continuous (precision (I:=I)) :=
    continuous_const.sub (cv.add cv.matrix_conjTranspose)
  have v : (precision θ).PosDef := h
  have u := ((isUnit_iff_isUnit_det _).mp v.isUnit).ne_zero
  have c : ContinuousAt Ring.inverse (precision θ).det := by
    simpa only [show (Ring.inverse : ℂ → ℂ) = (fun a => a⁻¹) from
      funext Ring.inverse_eq_inv] using (continuousAt_id.inv₀ u)
  exact (continuousAt_matrix_inv _ c).comp pc.continuousAt

/-- Local unbiasedness is required only in a neighbourhood of the chosen
    covariance, relative to the positive definite cone. -/
def LocalMean (C : Type) [Fintype C] (T : Mx I → J → ℝ)
    (P : Mx I → J → Fn (Axis I)) : Prop :=
  ∀ A : Mx I, A.PosDef → ∀ i, ∀ᶠ B in 𝓝 A, B.PosDef →
    (∫ Z, P A i (scatter Z) ∂law C B) = T B i

def evalRule (P : Mx I → J → Fn (Axis I)) (A : Mx I)
    (Z : C → I → ℂ) (i : J) := P A i (scatter Z)

theorem centered_wish (C : Type) [Fintype C] [Fintype J]
    (T : Mx I → J → ℝ) (P : Mx I → J → Fn (Axis I))
    (pol : ∀ A : Mx I, A.PosDef → ∀ i, Poly (P A i))
    (loc : LocalMean C T P) :
    Measurable (evalRule (C:=C) P 1) ∧
    ∀ A : Mx I, A.PosDef →
      evalRule P 1 =ᵐ[law C A] evalRule P A ∧
      ∀ i, Integrable (fun Z => evalRule P 1 Z i) (law C A) ∧
        (∫ Z, evalRule P 1 Z i ∂law C A) = T A i := by
  have pos (x : Param I) (h : x ∈ cone I) : (covariance x).PosDef :=
    (show (precision x).PosDef from h).inv
  have r := common_scatter_rule C (fun u => T (covariance u)) (fun u => P (covariance u))
    (fun u h => pol _ (pos u h)) (by
      intro x hx i
      filter_upwards [(cone_open I).eventually_mem hx,
        (cov_cont hx).eventually (loc _ (pos x hx) i)] with b hb q
      exact ⟨hb,wish_poly_int C (pos b hb) (pol _ (pos x hx) i), q (pos b hb)⟩)
  simp only [at_identity] at r
  refine ⟨r.1,?_⟩
  intro A ha
  obtain ⟨x,e⟩ := cone_covers ha
  change covariance (encode A⁻¹) = A at e
  have a := r.2 _ x
  simp only [e,show model C (encode A⁻¹) = law C A from congrArg (law C) e] at a
  exact ⟨a.1,a.2.1⟩

#print axioms cov_cont
#print axioms centered_wish
end PriorCheck.Scatter