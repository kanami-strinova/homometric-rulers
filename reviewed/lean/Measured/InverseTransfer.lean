import InverseWhite
import InverseHilbert
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C K : Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype K]
    {A R B : Mx I} {x y : Space I C} {P Q : Fn (Axis I)}
set_option maxHeartbeats 1200000

def Represents (x : Space I C) (P : Fn (Axis I)) : Prop :=
  (⇑x =ᵐ[law C 1] fun Z => P (scatter Z))

lemma map_inner (hr : IsUnit R) (eq : R * Rᴴ = A)
    (p : Poly P) (q : Poly Q) (hx : Represents x P) (hy : Represents y Q) :
    inner C A (pull R P) (pull R Q) = ⟪x,y⟫_ℝ := by
  have m : Measurable (fun Z : C → I → ℂ =>
    pull R P (scatter Z) * pull R Q (scatter Z)) := ((Stat.pm (pull_poly R p)).comp (scatter_meas (C:=C))).mul
    ((Stat.pm (pull_poly R q)).comp scatter_meas)
  rw [inner,mean,←eq,←Wish.law_map C hr,integral_map (Wish.matAct_meas _).aemeasurable
    m.aestronglyMeasurable,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with z a b
  simp only [Function.comp_apply,pull_scatter hr,a,b]
  exact mul_comm _ _

lemma map_response (hr : IsUnit R) (eq : R * Rᴴ = A)
    (p : Poly P) (hx : Represents x P)
    (mem : MemLp (Wish.likelihood (white R B)) 2 (law C 1)) :
    (∫ Z, likelihoodAt R B Z * pull R P (scatter Z) ∂law C A) =
      ⟪x,lvec C (white R B)⟫_ℝ := by
  have m : Measurable (fun Z : C → I → ℂ =>
    likelihoodAt R B Z * pull R P (scatter Z)) := ((Wish.likelihood_meas (white R B)).comp
    (Wish.matAct_meas (J:=C) R⁻¹)).mul ((Stat.pm (pull_poly R p)).comp scatter_meas)
  rw [←eq,←Wish.law_map C hr,integral_map (Wish.matAct_meas _).aemeasurable
    m.aestronglyMeasurable,L2.inner_def,lvec,vec,dif_pos mem]
  apply integral_congr_ae
  filter_upwards [hx,mem.coeFn_toLp] with z a b
  simp only [Function.comp_apply,pull_scatter hr,likelihoodAt,Wish.matAct_inv hr,a,b]
  rfl

lemma at_base (hr : IsUnit R) (eq : R * Rᴴ = A) : white R A = 1 := by
  have h := nonsing_inv_mul R ((isUnit_iff_isUnit_det _).mp hr)
  unfold white
  rw [←eq,←Matrix.mul_assoc,h,one_mul,←conjTranspose_mul,h,conjTranspose_one]

lemma white_tends (hr : IsUnit R) (eq : R * Rᴴ = A) :
    Tendsto (fun B => white R B - 1) (𝓝 A) (𝓝 0) := by
  have h : Continuous (fun B => white R B - 1) := by
    unfold white
    fun_prop
  simpa only [at_base hr eq,sub_self] using h.tendsto A

omit [Fintype K] in
theorem frame_of_basis (hr : IsUnit R) (eq : R * Rᴴ = A)
    {p : K → Fn (Axis I)} {g : K → ℝ} {u : Mx I → K → ℝ} {f : K → Space I C}
    (poly : ∀ k, Poly (p k)) (rep : ∀ k, Represents (f k) (p k))
    (pos : ∀ k, 0 < g k)
    (gram : ∀ k j, ⟪f k,f j⟫_ℝ = if k = j then g k else 0)
    (van : ∀ k, u 0 k = 0)
    (mix : ∀ᶠ Y in 𝓝 (0 : Mx I), Y.IsHermitian → ∀ k,
      ⟪f k,lvec C (1+Y)⟫_ℝ = g k * u Y k) :
    Frame C A (fun k => pull R (p k)) g (fun B => u (white R B - 1)) := by
  have h : A.PosDef := eq ▸ Wish.cov_pos hr
  refine ⟨⟨h,fun k => pull_poly _ (poly k),pos,fun k j =>
    (map_inner hr eq (poly k) (poly j) (rep k) (rep j)).trans (gram k j)⟩,
    by simpa only [at_base hr eq,sub_self] using van, R,hr,eq,?_⟩
  filter_upwards [(white_tends hr eq).eventually mix,(white_tends hr eq).eventually
    (square_mem C)] with B b t hb k
  have herm := (white_pos hr hb).1.sub isHermitian_one
  have m := t herm
  have a := b herm k
  rw [add_sub_cancel] at m a
  exact (map_response hr eq (poly k) (rep k) m).trans a

#print axioms map_inner
#print axioms map_response
#print axioms frame_of_basis
end PriorCheck.Inverse