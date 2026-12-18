import BlocksRisk
import Covariance
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
namespace AllMean
open Finset

variable {s b n : ℕ} {q h : ℝ}
abbrev Hist (n : ℕ) := Fin n → Bool
abbrev Data (s b n : ℕ) := Fin s → Fin b → Hist n
abbrev Obs (s b n : ℕ) := Fin n → Fin s × Fin b → Bool
abbrev Signal (s b : ℕ) := Fin s → Fin b

def transpose : Data s b n ≃ Obs s b n where
  toFun y := fun l p => y p.1 p.2 l
  invFun y := fun i j l => y l (i,j)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def obsLaw (q : ℝ) (pos : Signal s b) (y : Obs s b n) :=
  ∏ l, likelihood1 (fun p : Fin s × Fin b => prob q (pos p.1) p.2) (y l)

noncomputable def trialWeight (q : ℝ) (x : Fin s → Trial b (Hist n)) :=
  base (joint (base (coin q)) (fun _ => true)) x

lemma column (q : ℝ) (i : Fin b) (y : Fin b → Hist n) :
    pmf (base (coin q)) (fun _ => true) i y =
      ∏ l, ∏ j, prob q i j (y j l) := by
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  by_cases e : j = i
  · simp only [prob,e,if_true,Fintype.prod_boole]
    simp only [funext_iff]
    split <;> simp_all
  · simp [prob,base,e]

lemma full_weight (q : ℝ) (pos : Signal s b) (y : Data s b n) :
    trialWeight q (fun i => (pos i,y i)) =
      (1/(b:ℝ))^s * obsLaw q pos (transpose y) := by
  change (∏ i, (1/(b:ℝ))*pmf (base (coin q)) (fun _ => true) (pos i) (y i)) = _
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  congr 1
  simp_rw [column]
  rw [prod_comm]
  apply prod_congr rfl
  intro l _
  unfold likelihood1
  rw [← univ_product_univ,prod_product]
  rfl

def unpack :
    ((Fin s → Trial b (Hist n))) ≃ Signal s b × Data s b n where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def risk (q h : ℝ) (pos : Signal s b) (est : Obs s b n → Fin s → Fin b → ℝ) :=
  ∑ y, obsLaw q pos y * (∑ i, loss h (est y i) (pos i))

lemma prob_total (q : ℝ) (i j : Fin b) : ∑ z, prob q i j z = 1 := by
  by_cases h : j=i <;> simp [prob,h,coin]

lemma obs_norm (q : ℝ) (pos : Signal s b) : ∑ y : Obs s b n, obsLaw q pos y = 1 := by
  unfold obsLaw
  rw [← Fintype.prod_sum (fun _ : Fin n =>
    likelihood1 (fun p : Fin s × Fin b => prob q (pos p.1) p.2))]
  apply prod_eq_one
  intro _ _
  unfold likelihood1
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => prob_total _ _ _

lemma obs_nonneg (hq : 0 < q) (hq' : q < 1) (pos : Signal s b) (y : Obs s b n) :
    0 ≤ obsLaw q pos y := by
  unfold obsLaw likelihood1
  refine prod_nonneg fun _ _ => prod_nonneg fun _ _ => ?_
  unfold prob coin
  dsimp
  split <;> split <;> linarith

theorem bayes (hq : 0 < q) (hq' : q < 1) (hb : 2 ≤ b) (he : (b:ℝ)*q^n=1)
    (h : ℝ) (est : Obs s b n → Fin s → Fin b → ℝ) :
    (s:ℝ)*(h^2/4) ≤ ∑ pos, (1/(b:ℝ))^s * risk q h pos est := by
  have hc : ∑ z, coin q z = 1 := by simp [coin]
  have hn : ∀ y : Hist n, 0 ≤ base (coin q) y := by
    intro y
    apply prod_nonneg
    intro _ _
    unfold coin
    split <;> linarith
  have he' : (b:ℝ) * base (coin q) (fun _ : Fin n => true) = 1 := by
    simpa [base,coin] using he
  refine (many_blocks hn (total_base hc) (fun _ => true) he' hb h (fun y => est (transpose y))).trans_eq ?_

  let f := fun p : Signal s b × Data s b n =>
    (1/(b:ℝ))^s * (obsLaw q p.1 (transpose p.2) * ∑ i, loss h (est (transpose p.2) i) (p.1 i))
  calc
    _ = ∑ p, f p := by
      apply Fintype.sum_equiv unpack
      intro x
      have hw := full_weight q (fun i => (x i).1) (fun i => (x i).2)
      dsimp only [f,unpack,Equiv.coe_fn_mk]
      unfold trialWeight at hw
      rw [hw,mul_assoc]
    _ = _ := by
      rw [← univ_product_univ,sum_product]
      apply sum_congr rfl
      intro pos _
      unfold risk
      rw [mul_sum]
      exact Fintype.sum_equiv transpose _ _ (fun _ => rfl)

#print axioms bayes
end AllMean


