import InverseObserved
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C : Type} [Fintype I] [Fintype C]
set_option maxHeartbeats 1000000

def component (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

def transport (R : Mx I) (x : Axis I → ℝ) (a : Axis I) : ℝ :=
  ∑ i, ∑ j, component a.2.2 ((conj (R a.1 i) * R a.2.1 j) *
    ((x (i,j,false) : ℂ) + (x (i,j,true) : ℂ) * Complex.I))

lemma transport_poly (R : Mx I) (a : Axis I) : Poly (fun x => transport R x a) := by
  unfold transport
  refine Stat.psum _ _ (fun i => Stat.psum _ _ (fun j => ?_))
  generalize conj (R a.1 i) * R a.2.1 j = c
  cases e : a.2.2 <;> simp [component,Complex.mul_re,Complex.mul_im]
  · exact Stat.plin ((Poly.const _).mul (.coord _)) ((Poly.const _).mul (.coord _))
  · exact ((Poly.const _).mul (.coord _)).add ((Poly.const _).mul (.coord _))

omit [Fintype I] in
lemma axis_sum (Z : C → I → ℂ) (i j : I) :
    (scatter Z (i,j,false) : ℂ) + (scatter Z (i,j,true) : ℂ) * Complex.I =
      ∑ c, conj (Z c i) * Z c j := by
  simp only [scatter,cell,if_true,Bool.false_eq_true,if_false,
    Complex.ofReal_sum,sum_mul,←sum_add_distrib,Complex.re_add_im]

lemma transport_scatter (R : Mx I) (Z : C → I → ℂ) :
    transport R (scatter Z) = scatter (Wish.matAct R Z) := by
  funext a
  have e : (∑ c, conj (Wish.matAct R Z c a.1) * Wish.matAct R Z c a.2.1) =
      ∑ i, ∑ j, (conj (R a.1 i) * R a.2.1 j) * ∑ c, conj (Z c i) * Z c j := by
    simp only [Wish.matAct,mulVec,dotProduct,map_sum,map_mul,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun c _ => by ring
  unfold transport
  simp_rw [axis_sum]
  have d : scatter (Wish.matAct R Z) a =
      component a.2.2 (∑ c, conj (Wish.matAct R Z c a.1) * Wish.matAct R Z c a.2.1) := by
    cases b : a.2.2 <;> simp [scatter,cell,component,b,Complex.re_sum,Complex.im_sum]
  rw [d,e]
  cases b : a.2.2 <;> simp only [component,Bool.false_eq_true,if_false,if_true,
    Complex.re_sum,Complex.im_sum]

variable [DecidableEq I]

def pull (R : Mx I) (p : Fn (Axis I)) : Fn (Axis I) := fun x => p (transport R⁻¹ x)

lemma pull_poly (R : Mx I) {p : Fn (Axis I)} (hp : Poly p) : Poly (pull R p) :=
  Stat.psub hp _ (transport_poly _)

lemma pull_scatter {R : Mx I} (hr : IsUnit R) (p : Fn (Axis I)) (Z : C → I → ℂ) :
    pull R p (scatter (Wish.matAct R Z)) = p (scatter Z) := by
  rw [pull,transport_scatter,Wish.matAct_inv hr]

#print axioms transport_poly
#print axioms transport_scatter
#print axioms pull_scatter
end PriorCheck.Inverse