import InverseMoment
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {C I K J : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype C]
  {A R : Mx I} {p : K → Fn (Axis I)} {g : K → ℝ}
set_option maxHeartbeats 1000000

def white (R B : Mx I) := R⁻¹ * B * (R⁻¹)ᴴ

lemma white_pos (hr : IsUnit R) {B : Mx I} (hb : B.PosDef) : (white R B).PosDef := by
  have hu : IsUnit R⁻¹ := by
    rw [isUnit_iff_isUnit_det,det_nonsing_inv,Ring.inverse_eq_inv]
    exact ((isUnit_iff_isUnit_det _).mp hr).inv
  exact hb.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)

lemma white_cancel (hr : IsUnit R) (B : Mx I) : R * white R B * Rᴴ = B := by
  have h := mul_nonsing_inv R ((isUnit_iff_isUnit_det _).mp hr)
  unfold white
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,one_mul,Matrix.mul_assoc,
    ← conjTranspose_mul,h,conjTranspose_one,mul_one]

def likelihoodAt (R B : Mx I) (Z : C → I → ℂ) :=
  Wish.likelihood (white R B) (Wish.matAct R⁻¹ Z)

lemma response (C : Type) [Fintype C] (hr : IsUnit R) (eq : R * Rᴴ = A)
    {B : Mx I} (hb : B.PosDef) (P : Fn (Axis I)) :
    mean C B P = ∫ Z, likelihoodAt R B Z * P (scatter Z) ∂law C A := by
  have h := Wish.local_response hr (white_pos hr hb) (fun Z : C → I → ℂ => P (scatter Z))
  rw [white_cancel hr,eq] at h
  exact h

def estimate (p : K → Fn (Axis I)) (g : K → ℝ) (c : K → J → ℝ) (b : J → ℝ)
    (i : J) : Fn (Axis I) :=
  fun x => b i + synth p g (fun k => c k i) x

omit [Fintype I] [DecidableEq I] in
lemma estimate_poly (hp : ∀ k, Poly (p k)) (g : K → ℝ) (c : K → J → ℝ)
    (b : J → ℝ) (i : J) : Poly (estimate p g c b i) :=
  (Poly.const _).add (synth_poly hp _ _)

lemma synth_mean (s : Spectrum C A p g) {B : Mx I} (hb : B.PosDef) {u : K → ℝ}
    (co : ∀ k, mean C B (p k) = g k * u k) (c : K → ℝ) :
    mean C B (synth p g c) = ∑ k, c k * u k := by
  rw [mean_synth C hb s.poly]
  exact sum_congr rfl fun k _ => by rw [co,←mul_assoc,div_mul_cancel₀ _ (s.positive k).ne']

lemma estimate_mean (s : Spectrum C A p g) {B : Mx I} (hb : B.PosDef) {u : K → ℝ}
    (co : ∀ k, mean C B (p k) = g k * u k) (c : K → J → ℝ) (b : J → ℝ) (i : J) :
    mean C B (estimate p g c b i) = b i + ∑ k, c k i * u k := by
  letI := Wish.law_prob C hb
  rw [← synth_mean s hb co (fun k => c k i)]
  unfold mean estimate
  rw [integral_add (integrable_const _) (wish_poly_int C hb (synth_poly s.poly _ _))]
  simp

theorem risk [Fintype J] (s : Spectrum C A p g) (zero : ∀ k, mean C A (p k) = 0)
    (c : K → J → ℝ) (b v : J → ℝ) :
    mean C A (fun x => ∑ i, (estimate p g c b i x - v i)^2) =
      (∑ i, (b i - v i)^2) + ∑ k, ∑ i, (c k i)^2 / g k := by
  have t (i : J) : Poly (fun x => (estimate p g c b i x - v i)^2) :=
    (Wick.sub_poly (estimate_poly s.poly _ _ _ _) (.const _)).pow _
  rw [mean,integral_finset_sum _ (fun i _ => wish_poly_int C s.pos (t i)),sum_comm
    (f:=fun k i => (c k i)^2 / g k),←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have z : mean C A (synth p g (fun k => c k i)) = 0 := by
    simp only [mean_synth C s.pos s.poly,zero,mul_zero,sum_const_zero]
  simpa only [estimate,mean,add_sub_right_comm] using shifted_square s _ z (b i-v i)

#print axioms response
#print axioms estimate_mean
#print axioms risk
end PriorCheck.Inverse