import Padded
namespace AllMean

lemma convex_power (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    3*x^n-2 ≤ (3*x-2)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have e := mul_le_mul_of_nonneg_right ih (show 0 ≤ 3*x-2 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hx (n:=n))) (sub_nonneg.mpr hx)]

theorem rate_comparison {s p n : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hb : 2 ≤ p/s)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (he : (↑(p/s : ℕ) : ℝ)*q^n=1)
    {r : ℝ} (_hr : 0 < r) (hr' : r^n ≤ 1 + (p:ℝ)/s) :
    r-1 ≤ 3*(1/q-1) := by
  let b := p/s
  have hb'' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (p:ℝ)/s < (b:ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (show p < (b+1)*s from (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self b))
  have hc : (1/q)^n = (b:ℝ) := by
    rw [div_pow,one_pow,div_eq_iff (by positivity)]
    exact he.symm
  have hh : 1 ≤ 1/q := by rw [le_div_iff₀ hq]; linarith
  have hm := convex_power n hh
  rw [hc] at hm
  have hle : r ≤ 3*(1/q)-2 := by
    apply le_of_not_gt
    intro g
    have g' := pow_lt_pow_left₀ g (by linarith) (show n≠0 by omega)
    linarith
  linarith

lemma desired_root {s n p : ℕ} (hn : 1 ≤ n) (_hs : 1 ≤ s) :
    ∃ r : ℝ, 0 < r ∧ r^n = 1 + (p:ℝ)/s := by
  let x := 1+(p:ℝ)/s
  have hx : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have hx' : 0 < x := by linarith
  obtain ⟨a,ha,_,ha'⟩ := root_unit (a:=1/x) (by positivity)
    (by rw [div_le_iff₀ hx'];linarith) hn
  exact ⟨1/a,by positivity,by rw [div_pow,one_pow,ha',one_div_one_div]⟩

#print axioms rate_comparison
end AllMean


