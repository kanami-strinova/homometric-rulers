import Scale
open Finset
noncomputable section
namespace Joint

/-- An arbitrary finite collection of rectangular energies at a triple.
    The trace comparison and the inverse-information test are distinct
    hypotheses. No power in the global budget appears among the hypotheses. -/
structure BlockTest (mgh mh mj gap v L : ℝ) (ι : Type) where
  rect : Finset ι
  mass : ι → ℝ
  cost : ι → ℝ
  info : ℝ
  mass0 : ∀ i ∈ rect, 0 ≤ mass i
  count : ∑ i ∈ rect, mass i ≤ mgh + mh + mj
  cubic : ∀ i ∈ rect, cost i ≤ L*(mass i)^3*gap
  linear : ∀ i ∈ rect, cost i ≤ L*mass i*gap^3
  traceBound : info ≤ 2 * ∑ i ∈ rect, cost i
  dualBound : 1 ≤ 4*v*info

lemma blockTests {m₁ m₂ m₃ x v L M : ℝ} {ι : Type}
    (a : BlockTest m₁ m₂ m₃ x v L ι)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hL : 0 < L) (hM : 0 < M)
    (h₁ : m₁ < 2*M) (h₂ : m₂ < 2*M) (h₃ : m₃ < 2*M) :
    1 ≤ (1728*L)*v*M^3*x ∧ 1 ≤ (1728*L)*v*M*x^3 := by
  have mass : ∑ i ∈ a.rect, a.mass i ≤ 6*M := by linarith [a.count]
  have info := a.dualBound.trans
    (mul_le_mul_of_nonneg_left a.traceBound (show 0 ≤ 4*v by positivity))
  constructor
  · have first : ∑ i ∈ a.rect, a.cost i ≤ L*(6*M)^2*x*(∑ i ∈ a.rect, a.mass i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have n := a.mass0 i hi
      have t := (single_le_sum a.mass0 hi).trans mass
      apply (a.cubic i hi).trans
      have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n t 2)
        (show 0 ≤ L*x*a.mass i by positivity)
      linarith
    have u := first.trans (mul_le_mul_of_nonneg_left mass (by positivity))
    have t := mul_le_mul_of_nonneg_left u (show 0 ≤ 8*v by positivity)
    linarith
  · have second : ∑ i ∈ a.rect, a.cost i ≤ L*x^3*(∑ i ∈ a.rect, a.mass i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact (a.linear i hi).trans (le_of_eq (by ring))
    have u := second.trans (mul_le_mul_of_nonneg_left mass (by positivity))
    have t := mul_le_mul_of_nonneg_left u (show 0 ≤ 8*v by positivity)
    linarith [show 0 ≤ L*v*M*x^3 by positivity]

/-- No real roots or rounding limits are needed. -/
lemma pickScale (Q : ℝ) (n : ℕ) (l : 1 ≤ Q) (u : Q ≤ (n:ℝ)) :
    ∃ r : ℝ, 1 ≤ r ∧ Q ≤ r^5 ∧ r^5 ≤ 32*Q := by
  classical
  have t : 1 ≤ (n:ℝ) := l.trans u
  have ex : ∃ k : ℕ, Q ≤ (k:ℝ)^5 :=
    ⟨n,u.trans (by simpa using pow_le_pow_right₀ t (show 1 ≤ 5 by decide))⟩
  have q := Nat.find_spec ex
  cases a : Nat.find ex with
  | zero =>
    rw [a] at q
    norm_num at q
    linarith
  | succ j =>
    rw [a, Nat.cast_succ] at q
    refine ⟨(j:ℝ)+1, by simp, q, ?_⟩
    by_cases z : j = 0
    · simp only [z,Nat.cast_zero,zero_add,one_pow]
      linarith
    have jp : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    have nlt := Nat.find_min ex (show j < Nat.find ex by rw [a]; omega)
    have ub : (j:ℝ)^5 < Q := lt_of_not_ge nlt
    have p := pow_le_pow_left₀ (show 0 ≤ (j:ℝ)+1 by positivity)
      (show (j:ℝ)+1 ≤ 2*j by linarith) 5
    linarith

lemma finishScale {A B C Q r d : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 < C) (hQ : 1 ≤ Q) (hd : Q ≤ d) (hb : 1 ≤ 6*Q*B)
    (hr : 1 ≤ r) (hrl : Q ≤ r^5) (hru : r^5 ≤ 32*Q)
    (h : A ≤ 8 * (C*r^3*B + 9/d + 24/r^2)) :
    (A/B)^5 ≤ (8*(C+198))^5 * 32^3 * Q^3 := by
  have dp : 0 < d := by linarith
  have rp : 0 < r := by linarith
  have n : 9/d ≤ 54*r^3*B := by
    rw [div_le_iff₀ dp]
    have y := mul_le_mul_of_nonneg_right hd hB.le
    have z := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n:=3))
      (show 0 ≤ d*B by positivity)
    linarith
  have m : 24/r^2 ≤ 144*r^3*B := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hrl hB.le]
  have p : A/B ≤ 8*(C+198)*r^3 := by rw [div_le_iff₀ hB]; linarith
  apply (pow_le_pow_left₀ (div_nonneg hA hB.le) p 5).trans
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hru 3)
    (show 0 ≤ (8*(C+198))^5 by positivity)
  linarith

/-- Explicit real-valued estimate after summing the three-lag tests.
    A,B are normalized losses; w are weights divided by dimension squared.
    The zero-lag envelope was separated out as 1/d. -/
theorem fromTests {n : ℕ} {s : Finset ℕ} {C Q A B : ℝ} {m v w : ℕ → ℝ}
    (t : Tests s (n:ℝ) C m v w) (q : 1 ≤ Q) (qd : Q ≤ n)
    (pa : 0 ≤ A) (pb : 0 < B) (floorB : 1 ≤ 6*Q*B)
    (num : A ≤ 8*(1/(n:ℝ) + ∑ i ∈ s, w i / m i))
    (den : ∑ i ∈ s, w i * v i ≤ B) :
    (A / B)^5 ≤ (8*(C+198))^5 * 32^3 * Q^3 := by
  obtain ⟨r,hr,lo,hi⟩ := pickScale Q n q qd
  apply finishScale pa pb t.hc q qd floorB hr lo hi
  have hrt : 0 < r := by linarith
  have hn : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self
  have hu := total t hrt n hn
  have hC := t.hc
  have step := mul_le_mul_of_nonneg_left den (show 0 ≤ C*r^3 by positivity)
  rw [show (9:ℝ)/n=1/(n:ℝ)+8/(n:ℝ) by ring]
  linarith

theorem fromBlocks {n : ℕ} {s : Finset ℕ} {L Q A B : ℝ} {m v w : ℕ → ℝ} {ι : Type}
    (u : ∀ i ∈ s, (i:ℝ) ≤ n ∧ 1 ≤ m i ∧ m i ≤ n ∧
      0 ≤ v i ∧ 0 ≤ w i ∧ w i ≤ 2/(n:ℝ))
    (bl : ∀ g ∈ s, ∀ h ∈ s, ∀ j ∈ s, g < h → h < j →
      BlockTest (m g) (m h) (m j) ((j:ℝ)-g) (v h) L ι)
    (l : 0 < L) (q : 1 ≤ Q) (qd : Q ≤ n)
    (pa : 0 ≤ A) (pb : 0 < B) (floorB : 1 ≤ 6*Q*B)
    (num : A ≤ 8*(1/(n:ℝ) + ∑ i ∈ s, w i / m i))
    (den : ∑ i ∈ s, w i * v i ≤ B) :
    (A/B)^5 ≤ (8*(1728*L+198))^5 * 32^3 * Q^3 := by
  apply fromTests _ q qd pa pb floorB num den
  refine ⟨q.trans qd, by positivity, u, ?_⟩
  intro g gs h hs j js gh hj M hM gm hm jm
  have hx : 0 ≤ (j:ℝ)-g := sub_nonneg.mpr (Nat.cast_le.mpr (gh.trans hj).le)
  exact blockTests (bl g gs h hs j js gh hj) hx (u h hs).2.2.2.1 l hM gm hm jm

#print axioms packed
#print axioms linear_test
#print axioms total
#print axioms fromBlocks
end Joint
