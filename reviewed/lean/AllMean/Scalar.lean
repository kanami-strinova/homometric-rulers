import Final

namespace AllMean
open Finset
variable {n : ℕ}

/-- The dimension-one endpoint uses two possible means. -/
noncomputable def mass (q : ℝ) (i z : Bool) :=
  if i then (if z then (1:ℝ) else 0) else coin q z
noncomputable def mean1 (h : ℝ) (i : Bool) : ℝ := if i then h else 0
noncomputable def risk1 (q h : ℝ) (i : Bool) (est : (Fin n → ℝ) → ℝ) :=
  ∑ y : Hist n, base (mass q i) y *
    (est (fun j => value q h (y j)) - mean1 h i)^2

lemma scalar_nonneg {q : ℝ} (hq : 0 < q) (hq' : q < 1) (i z : Bool) :
    0 ≤ mass q i z := by
  unfold mass coin
  split <;> split <;> linarith

lemma scalar_moments {q h : ℝ} (hq : 0 < q) (hq' : q < 1) (hh : q*h^2=1-q)
    (i : Bool) : (∑ z, mass q i z) = 1 ∧
    (∑ z, mass q i z * value q h z) = mean1 h i ∧
    (∑ z, mass q i z * (value q h z-mean1 h i)^2) ≤ 1 := by
  cases i
  · have hm := moments hq hq' hh.le true false
    simpa only [mass,mean1,prob,centered, Bool.false_eq_true,if_false,sub_zero] using hm
  · simp [mass,mean1,value]

lemma lower_at_signal {q : ℝ} (hq : 0 < q) (hq' : q < 1) (h : ℝ)
    (est : (Fin n → ℝ) → ℝ) (i : Bool) :
    (mass q i true)^n * (est (fun _ => h) - mean1 h i)^2 ≤ risk1 q h i est := by
  let y : Hist n := fun _ => true
  have hy : base (mass q i) y = (mass q i true)^n := by simp [base,y]
  have hv : (fun j => value q h (y j)) = fun _ => h := by simp [y,value]
  unfold risk1
  rw [← hy,← hv]
  exact single_le_sum
    (f:=fun z : Hist n => base (mass q i) z *
      (est (fun j => value q h (z j)) - mean1 h i)^2)
    (fun z _ => mul_nonneg (prod_nonneg (fun _ _ => scalar_nonneg hq hq' _ _))
       (sq_nonneg _)) (mem_univ y)

theorem scalar_lower (hn : 1 ≤ n) :
    ∃ q h r : ℝ, 0 < q ∧ q < 1 ∧ 0 < h ∧ 0 < r ∧ r^n=2 ∧
    (∀ i : Bool, 0 ≤ mean1 h i ∧ (∑ z, mass q i z) = 1 ∧
      (∀ z, 0 ≤ mass q i z) ∧
      (∑ z, mass q i z * value q h z) = mean1 h i ∧
      (∑ z, mass q i z * (value q h z - mean1 h i)^2) ≤ 1) ∧
    ∀ g : (Fin n → ℝ) → ℝ, ∃ i, (r-1)/8 ≤ risk1 q h i g := by
  obtain ⟨q,h,hq,hq',he,hh,hh'⟩ := parameters (b:=2) hn le_rfl
  norm_num at he
  refine ⟨q,h,1/q,hq,hq',hh,by positivity,?_,?_,?_⟩
  · rw [div_pow,one_pow,div_eq_iff (by positivity),he]
  · intro i
    obtain ⟨ha,hb,hc⟩ := scalar_moments hq hq' hh' i
    exact ⟨by unfold mean1; split <;> linarith,ha,scalar_nonneg hq hq' i,hb,hc⟩
  · intro g
    have ha := lower_at_signal hq hq' h g false
    have hb := lower_at_signal hq hq' h g true
    have eh : 1/q-1 = h^2 := by field_simp; linarith
    rw [eh]
    have e : q^n = 1/2 := by linarith
    simp only [mean1,mass,coin,Bool.false_eq_true, if_false,if_true,e,one_pow] at ha hb
    by_cases h₁ : h^2/8 ≤ risk1 q h false g
    · exact ⟨false,h₁⟩
    · exact ⟨true,by nlinarith [sq_nonneg (2*g (fun _ => h)-h)]⟩

#print axioms scalar_lower
end AllMean
