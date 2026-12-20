import NormalWick
import Mathlib.Analysis.Calculus.ParametricIntegral
open Finset Classical MeasureTheory ProbabilityTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Shift
set_option maxHeartbeats 1000000

lemma w_envelope (R : ℝ) (hr : 0 ≤ R) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x u : ℝ, |u| ≤ R →
      |W 1 n (x-u)| ≤ c * Real.exp (n*|x|) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1,zero_le_one,by simp [W]⟩
    | succ n =>
      obtain ⟨c,hc,ac⟩ := ih n (by omega)
      obtain ⟨d,hd,ad⟩ := ih (n-1) (by omega)
      refine ⟨(1+R)*c+n*d,by positivity,?_⟩
      intro x u hu
      have q : |x-u| ≤ (1+R)*Real.exp |x| := by
        rw [add_mul,one_mul]
        have h : R ≤ R*Real.exp |x| := le_mul_of_one_le_right hr (Real.one_le_exp (abs_nonneg _))
        exact (abs_sub _ _).trans (add_le_add (by linarith [Real.add_one_le_exp |x|]) (hu.trans h))
      have b : Real.exp ((↑(n-1:ℕ):ℝ)*|x|) ≤ Real.exp ((↑(n+1:ℕ):ℝ)*|x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show n-1 ≤ n+1 by omega)) (abs_nonneg _))
      rw [raising,one_pow,one_mul,add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine (mul_le_mul q (ac x u hu) (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [Nat.cast_succ,add_mul (n:ℝ),Real.exp_add]
        ring_nf
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)),mul_assoc]
        exact mul_le_mul_of_nonneg_left ((ad x u hu).trans
          (mul_le_mul_of_nonneg_left b hd)) (by positivity)

lemma exp_abs_int (v : ℝ) :
    Integrable (fun x : ℝ => Real.exp (v*|x|)) (gaussianReal 0 1) := by
  have aux (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) (gaussianReal 0 1) :=
    integrable_of_mem_integrableExpSet (interior_subset (normal_interior t))
  refine ((aux v).add (aux (-v))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Pi.add_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,← neg_mul];exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma scalar_envelope (s R : ℝ) (hr : 0 ≤ R) (n : ℕ) :
    ∃ G : ℝ → ℝ, Integrable (fun x => (G x)^2) (gaussianReal 0 1) ∧
      ∀ x u : ℝ, |u| ≤ R → |scaled s x n u| ≤ G x := by
  let B := R / |s|
  have hb : 0 ≤ B := by unfold B;positivity
  obtain ⟨c,hc,w⟩ := w_envelope B hb n
  refine ⟨fun x => c * Real.exp ((n+B)*|x|) / |s^n|,?_,?_⟩
  · simp only [div_pow,mul_pow,← Real.exp_nat_mul,← mul_assoc]
    exact ((exp_abs_int (2*(n+B))).const_mul (c^2)).div_const _
  intro x u hu
  have h : |u/s| ≤ B := by rw [abs_div];exact div_le_div_of_nonneg_right hu (abs_nonneg _)
  have e : ell (u/s) x ≤ Real.exp (B * |x|) := by
    apply Real.exp_le_exp.mpr
    refine (sub_le_self _ (by positivity)).trans (le_trans (le_abs_self _) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  dsimp only
  rw [scaled,jet,abs_div,abs_mul,abs_of_pos (ell_pos _ _),add_mul,Real.exp_add,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (w x _ h) e (ell_pos _ _).le (by positivity)) (abs_nonneg _)

#print axioms scalar_envelope
end PriorCheck.Wick