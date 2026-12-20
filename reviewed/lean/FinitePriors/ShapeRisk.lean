import ShapeGram
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I E X : Type} [Fintype I] [Fintype E] [AddCommGroup X]
variable {M : Moment X} {p : I → X} {g : I → ℝ} {R : ℝ}

theorem vector_bessel (h : M.diagonal p g) (x : E → X) :
    (∑ i, ∑ e, (M.pair (x e) (p i))^2 / g i) ≤ ∑ e, M.pair (x e) (x e) := by
  rw [sum_comm]
  exact sum_le_sum fun e _ => Moment.bessel h (x e)

lemma square_sum (d : I → ℝ) (nn : ∀ i, 0 ≤ d i) :
    (∑ i, (d i)^2) ≤ (∑ i, d i)^2 := by
  rw [sq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => nn j) (mem_univ i)) (nn i)

lemma perturbed (gp : ∀ i, 0 < g i)
    (c a : I → E → ℝ) (d : I → ℝ) (nn : ∀ i, 0 ≤ d i)
    (ret : (∑ i, ∑ e, (a i e)^2 / g i) ≤ R^2)
    (point : ∀ i, (∑ e, (c i e - a i e)^2 / g i) ≤ (d i)^2)
    (total : (∑ i, d i) ≤ R) :
    (∑ i, ∑ e, (c i e)^2 / g i) ≤ 4*R^2 := by
  have q : (∑ i, (d i)^2) ≤ R^2 := (square_sum d nn).trans
    (pow_le_pow_left₀ (sum_nonneg (fun i _ => nn i)) total _)
  calc
    _ ≤ ∑ i, (2*(∑ e, (a i e)^2 / g i) + 2*(d i)^2) := by
      refine sum_le_sum fun i _ => ?_
      have h := mul_le_mul_of_nonneg_left (point i) (by norm_num : (0:ℝ) ≤ 2)
      apply le_trans _ (add_le_add le_rfl h)
      rw [mul_sum,mul_sum,←sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (c i e-2*a i e)]) (gp i).le
    _ ≤ _ := by rw [sum_add_distrib,←mul_sum,←mul_sum];linarith

theorem risk (h : M.diagonal p g) (one : X)
    (unit : M.pair one one = 1) (zero : ∀ i, M.pair one (p i) = 0)
    (c a : I → E → ℝ) (d : I → ℝ) (nn : ∀ i, 0 ≤ d i)
    (ret : (∑ i, ∑ e, (a i e)^2 / g i) ≤ R^2)
    (point : ∀ i, (∑ e, (c i e - a i e)^2 / g i) ≤ (d i)^2)
    (total : (∑ i, d i) ≤ R) (bias : E → ℝ) (small : energy bias ≤ 4*R^2) :
    let residual := fun e => M.scale (bias e) one + M.rule p g (fun i => c i e)
    (∑ e, M.pair (residual e) (residual e)) ≤ 8*R^2 := by
  intro residual
  have first (e : E) : M.pair (residual e) (residual e) =
      (bias e)^2 + ∑ i, (c i e)^2 / g i := by
    let y := M.rule p g (fun i => c i e)
    have z : M.pair one y = 0 := Moment.centered _ _ zero
    change M.pair (M.scale (bias e) one + y) (M.scale (bias e) one + y) = _
    rw [M.add,M.mul,M.sym one (M.scale _ _+_),M.sym y (M.scale _ _+_),M.add,M.add,M.mul,M.mul,
      M.sym y one,z,unit,show M.pair y y = _ from Moment.rule_variance h (fun i => c i e)]
    ring
  simp only [first,sum_add_distrib]
  rw [sum_comm (f:=fun e i => (c i e)^2 / g i)]
  unfold energy at small
  linarith [perturbed h.1 c a d nn ret point total]

#print axioms vector_bessel
#print axioms risk
end PriorCheck.Shape
