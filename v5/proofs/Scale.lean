import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Basic

open Finset
noncomputable section
namespace Joint

/-- Remove the first member of a sorted class while retaining the previous
two. The potential accounts for a span once at each of its two ends. -/
lemma strip (s : Finset ℕ) (score : ℕ → ℝ) (d D E : ℝ)
    (hD : 0 ≤ D) (g k : ℕ) (hg : g < k)
    (hgD : (g:ℝ) ≤ d) (hkD : (k:ℝ) ≤ d) (hk : score k ≤ E)
    (hor : ∀ i ∈ s, k < i)
    (hp : ∀ i ∈ s, (i:ℝ) ≤ d ∧ score i ≤ E)
    (htri : ∀ a ∈ insert g (insert k s), ∀ b ∈ insert g (insert k s),
      ∀ c ∈ insert g (insert k s), a < b → b < c →
      score b ≤ D * ((c:ℝ) - a)) :
    score k + ∑ i ∈ s, score i ≤ E + D * (2*d - g - k) := by
  induction s using Finset.induction_on_min generalizing g k with
  | h0 =>
    rw [sum_empty]
    linarith [mul_nonneg hD (show 0 ≤ 2*d - (g:ℝ) - k by linarith)]
  | @step j s hj ih =>
    have hn : j ∉ s := fun h => lt_irrefl j (hj j h)
    have hj0 := hp j (mem_insert_self j s)
    have kj := hor j (mem_insert_self j s)
    have carry := ih k j kj hkD hj0.1 hj0.2 hj
      (fun i hi => hp i (mem_insert_of_mem hi))
      (fun a ha b hb c hc => htri a (mem_insert_of_mem ha)
        b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    have step := htri g (by simp) k (by simp) j (by simp) hg kj
    rw [sum_insert hn]
    linarith

lemma packed (s : Finset ℕ) (score : ℕ → ℝ) (d D E : ℝ)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hp : ∀ i ∈ s, (i:ℝ) ≤ d ∧ score i ≤ E)
    (htri : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c →
      score b ≤ D * ((c:ℝ) - a)) :
    ∑ i ∈ s, score i ≤ 2*E + D*(2*d) := by
  have prod := mul_nonneg hD hd
  cases s using Finset.induction_on_min with
  | h0 => rw [sum_empty]; linarith
  | @step g s hg _ =>
    have gn : g ∉ s := fun h => lt_irrefl g (hg g h)
    have gp := hp g (mem_insert_self g s)
    rw [sum_insert gn]
    cases s using Finset.induction_on_min with
    | h0 => rw [sum_empty]; linarith [gp.2]
    | @step k s hk _ =>
      have kn : k ∉ s := fun h => lt_irrefl k (hk k h)
      have kp := hp k (mem_insert_of_mem (mem_insert_self k s))
      rw [sum_insert kn]
      have p := strip s score d D E hD g k (hg k (by simp)) gp.1 kp.1 kp.2 hk
        (fun i hi => hp i (mem_insert_of_mem (mem_insert_of_mem hi))) htri
      linarith [gp.2, mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) g),
        mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) k)]

def rate (r M : ℝ) := M / ((r+M)*(r+2*M))

lemma rate_eq {r M : ℝ} (hr : 0 < r) (hm : 0 < M) :
    rate r M = 1/(r+M) - 1/(r+2*M) := by
  unfold rate
  field_simp
  ring

lemma linear_test {r M v C x : ℝ} (hr : 0 < r) (hM : 0 < M) (hv : 0 ≤ v)
    (hC : 0 < C) (hx : 0 ≤ x)
    (h₁ : 1 ≤ C * v * M^3 * x) (h₂ : 1 ≤ C * v * M * x^3) :
    1/M ≤ C*r^3*v + 6/r * rate r M * x := by
  have hg : 0 ≤ rate r M := by unfold rate; positivity
  have p : 0 ≤ 6/r * rate r M * x := by positivity
  have q : 0 ≤ C*r^3*v := by positivity
  by_cases h : M^2 * x ≤ r^3
  · have u := mul_le_mul_of_nonneg_left h (show 0 ≤ C*v*M by positivity)
    apply le_add_of_le_of_nonneg _ p
    rw [div_le_iff₀ hM]
    linarith
  by_cases k : x ≤ r
  · have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx k 3)
      (show 0 ≤ C*v*M by positivity)
    apply le_add_of_le_of_nonneg _ p
    rw [div_le_iff₀ hM]
    linarith
  apply le_add_of_nonneg_of_le q
  unfold rate
  field_simp
  rw [div_le_div_iff₀ hM (by positivity)]
  rcases le_total M r with l|l
  · have u := mul_le_mul (show r+M ≤ 2*r by linarith)
      (show r+2*M ≤ 3*r by linarith) (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left u hr.le]
  · have u := mul_le_mul (show r+M ≤ 2*M by linarith)
      (show r+2*M ≤ 3*M by linarith) (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left u hr.le,
      mul_le_mul_of_nonneg_right (le_of_not_ge k) (sq_nonneg M)]

/-- Three-lag tests. The class is [M,2M), and the weights sum to at most
two over d per lag after normalization by d squared. -/
structure Tests (s : Finset ℕ) (d C : ℝ) (m v w : ℕ → ℝ) : Prop where
  hd : 1 ≤ d
  hc : 0 < C
  bound : ∀ i ∈ s, (i:ℝ) ≤ d ∧ 1 ≤ m i ∧ m i ≤ d ∧
    0 ≤ v i ∧ 0 ≤ w i ∧ w i ≤ 2/d
  tri : ∀ g ∈ s, ∀ h ∈ s, ∀ j ∈ s, g < h → h < j →
    ∀ M : ℝ, 0 < M → m g < 2*M → m h < 2*M → m j < 2*M →
     1 ≤ C*v h*M^3*((j:ℝ)-g) ∧ 1 ≤ C*v h*M*((j:ℝ)-g)^3

def score (C r : ℝ) (m v w : ℕ → ℝ) (i : ℕ) := w i / m i - C*r^3*(w i*v i)

variable {s : Finset ℕ} {d C : ℝ} {m v w : ℕ → ℝ}

lemma one_class (a : Tests s d C m v w) {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    ∑ i ∈ s.filter (fun i => M ≤ m i ∧ m i < 2*M), score C r m v w i ≤
      4/d/M + 24/r * rate r M := by
  have hd : 0 < d := by linarith [a.hd]
  have hc := a.hc
  have hg : 0 ≤ rate r M := by unfold rate; positivity
  let D := 2/d * (6/r * rate r M)
  have hD : 0 ≤ D := by unfold D; positivity
  have eq : 2*(2/d/M) + D*(2*d) = 4/d/M + 24/r * rate r M := by
    unfold D
    field_simp
    ring
  rw [← eq]
  apply packed _ _ _ _ _ hd.le hD (by positivity)
  · intro i hi
    obtain ⟨his,hm,_⟩ := mem_filter.mp hi
    obtain ⟨hi',_,_,hv,hw,hu⟩ := a.bound i his
    refine ⟨hi',?_⟩
    unfold score
    apply le_trans (sub_le_self _ (by positivity))
    exact (div_le_div_of_nonneg_right hu (hM.le.trans hm)).trans
      (div_le_div_of_nonneg_left (by positivity) hM hm)
  · intro g hg' h hh j hj gh hj'
    obtain ⟨gs,_,gu⟩ := mem_filter.mp hg'
    obtain ⟨hs,hm,hu⟩ := mem_filter.mp hh
    obtain ⟨js,_,ju⟩ := mem_filter.mp hj
    obtain ⟨_,_,_,hv,hw,wb⟩ := a.bound h hs
    have hx : 0 ≤ (j:ℝ)-g := sub_nonneg.mpr (Nat.cast_le.mpr (gh.trans hj').le)
    obtain ⟨t,u⟩ := a.tri g gs h hs j js gh hj' M hM gu hu ju
    have q := linear_test hr hM hv hc hx t u
    have x := mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le hM hm).trans q) hw
    have y := mul_le_mul_of_nonneg_right wb
      (show 0 ≤ 6/r * rate r M * ((j:ℝ)-g) by positivity)
    unfold score D
    rw [div_eq_mul_one_div]
    linarith

lemma bins (a : Tests s d C m v w) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ s.filter (fun i => m i < 2^n), score C r m v w i ≤
    8/d * (1 - 1/(2:ℝ)^n) + 24/r * (1/r - 1/(r+2^n)) := by
  have hd : 0 < d := by linarith [a.hd]
  induction n with
  | zero =>
    have e : s.filter (fun i => m i < (2:ℝ)^0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      simpa using (a.bound i hi).2.1
    rw [e,sum_empty,pow_zero]
    have l := one_div_le_one_div_of_le hr (show r ≤ r+1 by linarith)
    linarith [mul_nonneg (show 0 ≤ 24/r by positivity) (sub_nonneg.mpr l)]
  | succ n ih =>
    let M := (2:ℝ)^n
    have hM : 0 < M := by unfold M; positivity
    have t := one_class a hr hM
    have eq : s.filter (fun i => m i < 2^(n+1)) =
        s.filter (fun i => m i < M) ∪ s.filter (fun i => M ≤ m i ∧ m i < 2*M) := by
      ext i
      simp only [mem_union,mem_filter,pow_succ']
      change _ ∧ m i < 2*M ↔ _
      constructor
      · rintro ⟨hi,hi'⟩
        rcases lt_or_ge (m i) M with h|h
        · exact Or.inl ⟨hi,h⟩
        exact Or.inr ⟨hi,h,hi'⟩
      · rintro (⟨hi,h⟩|⟨hi,_,h⟩)
        · exact ⟨hi,by linarith⟩
        exact ⟨hi,h⟩
    have dis : Disjoint (s.filter (fun i => m i < M))
        (s.filter (fun i => M ≤ m i ∧ m i < 2*M)) := by
      exact disjoint_left.mpr (fun i hi hj =>
        (not_lt.mpr (mem_filter.mp hj).2.1) (mem_filter.mp hi).2)
    rw [eq,sum_union dis]
    apply (add_le_add ih t).trans
    rw [rate_eq hr hM, pow_succ']
    unfold M
    apply le_of_eq
    field_simp
    ring

lemma total (a : Tests s d C m v w) {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : d < (2:ℝ)^n) :
    ∑ i ∈ s, w i / m i ≤ C*r^3*(∑ i ∈ s, w i*v i) + 8/d + 24/r^2 := by
  have hd : 0 < d := by linarith [a.hd]
  have p := bins a hr n
  rw [filter_true_of_mem (fun i hi => lt_of_le_of_lt (a.bound i hi).2.2.1 hn)] at p
  unfold score at p
  rw [sum_sub_distrib, ← mul_sum] at p
  have e : 24/r*(1/r)=24/r^2 := by field_simp; ring
  have h1 : 0 ≤ 8/d * (1/(2:ℝ)^n) := by positivity
  have h2 : 0 ≤ 24/r * (1/(r+2^n)) := by positivity
  linarith

end Joint
