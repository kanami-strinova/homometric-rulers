import NormalEnvelope
import NormalMeasure
import NormalDensity
open Finset Classical MeasureTheory ProbabilityTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Shift
variable {I : Type} [Fintype I]
set_option maxHeartbeats 900000

lemma measW (n : ℕ) : Measurable (W 1 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact measurable_const
    | succ n =>
      rw [show W 1 (n+1) = fun x => x * W 1 n x - 1^2*n*W 1 (n-1) x from
        funext (raising 1 n)]
      exact (measurable_id.mul (ih n (by omega))).sub
        (measurable_const.mul (ih (n-1) (by omega)))

lemma axis_jet (i : I) (s : ℝ) (x : I → ℝ) (a : Idx I) (h : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u => jetP s x a (Function.update h i u))
      (jetP s x (bump i a) (Function.update h i t)) t := by
  let w := ∏ j ∈ univ.erase i, scaled s (x j) (a j) (h j)
  have e : (fun u => jetP s x a (Function.update h i u)) =
      (fun u => scaled s (x i) (a i) u * w) := by
    funext u
    unfold jetP
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e]
  convert (scaled_deriv s (x i) (a i) t).mul_const w using 1
  unfold jetP
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self,show bump i a i = a i + 1 by simp [bump]]
  congr 1
  exact prod_congr rfl fun j hj => by
    rw [bump,if_neg (mem_erase.mp hj).1,Function.update_of_ne (mem_erase.mp hj).1]

def integrand (s : ℝ) (f : Fn I) (a : Idx I) (h x : I → ℝ) := jetP s x a h * f x

lemma product_meas (s : ℝ) {f : Fn I} (hf : Measurable f) (a : Idx I) (h : I → ℝ) :
    Measurable (integrand s f a h) := by
  apply Measurable.mul _ hf
  unfold jetP
  apply Finset.measurable_prod
  intro i _
  have m := measurable_pi_apply (X:=fun _ : I => ℝ) i
  unfold scaled jet
  exact (((measW _).comp (m.sub measurable_const)).mul
    ((ell_meas _).comp m)).div_const _

lemma product_bound (s : ℝ) {f : Fn I}
    (hs : Integrable (fun x => f x ^ 2) (γ I)) (a : Idx I) (h : I → ℝ) :
    ∃ b : Fn I, Integrable b (γ I) ∧
      ∀ u : I → ℝ, (∀ i, |u i| ≤ |h i| + 1) → ∀ x, ‖integrand s f a u x‖ ≤ b x := by
  choose G gI gB using fun i => scalar_envelope s (|h i| + 1) (by positivity) (a i)
  let B := fun x : I → ℝ => ∏ i, G i (x i)
  have bg : Integrable (fun x => B x ^ 2) (γ I) := by
    simp only [B,← prod_pow]
    exact prod_integ _ (fun i t => G i t ^ 2) gI
  refine ⟨_,bg.add hs,?_⟩
  intro u hu x
  have hprod : |jetP s x a u| ≤ B x := by
    unfold jetP B
    rw [Finset.abs_prod]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => gB i _ _ (hu i))
  change ‖integrand s f a u x‖ ≤ B x ^ 2 + f x ^ 2
  rw [Real.norm_eq_abs,integrand,abs_mul]
  refine (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)).trans ?_
  nlinarith [sq_nonneg (B x - |f x|),sq_abs (f x)]

lemma product_int (s : ℝ) {f : Fn I} (hf : Measurable f)
    (hs : Integrable (fun x => f x ^ 2) (γ I)) (a : Idx I) (h : I → ℝ) :
    Integrable (integrand s f a h) (γ I) := by
  obtain ⟨_,hb,bd⟩ := product_bound s hs a h
  exact hb.mono' (product_meas s hf a h).aestronglyMeasurable
    (ae_of_all _ (bd h (fun _ => le_add_of_nonneg_right zero_le_one)))

#print axioms axis_jet
#print axioms product_bound
#print axioms product_int
end PriorCheck.Wick