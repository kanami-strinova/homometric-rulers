import Binary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Binary
open Finset

/-- A minimal interface for a positive integral. Restriction to integrable
functions avoids imposing order axioms on divergent expressions. -/
structure PositiveIntegral (X : Type) where
  eval : (X → ℝ) → ℝ
  ok : (X → ℝ) → Prop
  mono : ∀ f g, ok f → ok g → (∀ x, f x ≤ g x) → eval f ≤ eval g
  scale : ∀ c f, ok f → eval (fun x => c*f x) = c*eval f
  closed : ∀ c f, ok f → ok (fun x => c*f x)

variable {X Y S E : Type}

/-- p, q are expectation functionals on a family of nonnegative bounded tests.
Each test is integrated against the respective density. -/
structure Densities (P : Law S) (I : PositiveIntegral X) (f g : X → ℝ) where
  test : S → X → ℝ
  nonneg : ∀ t x, 0 ≤ test t x
  bounded : ∀ t x, test t x ≤ 1
  ok0 : ∀ t, I.ok (fun x => test t x*f x)
  ok1 : ∀ t, I.ok (fun x => test t x*g x)
  eval0 : ∀ t, P.p t = I.eval (fun x => test t x*f x)
  eval1 : ∀ t, P.q t = I.eval (fun x => test t x*g x)

variable {P : Law S} {I : PositiveIntegral X} {f g : X → ℝ}

theorem integrate_domination (d : Densities P I f g)
    (a : ℝ) (h : ∀ x, a*f x ≤ g x) (t : S) : a*P.p t ≤ P.q t := by
  rw [d.eval0,d.eval1,← I.scale a _ (d.ok0 t)]
  apply I.mono _ _ (I.closed _ _ (d.ok0 t)) (d.ok1 t)
  intro x
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x) (d.nonneg t x)

/-- One-observation lower likelihood ratio passes to n independent observations. -/
theorem replicas {n : ℕ} {a : ℝ} (ha : 0 < a) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, a*f x ≤ g x) (x : Fin n → X) :
    a^n * (∏ i, f (x i)) ≤ ∏ i, g (x i) := by
  have e : (∏ i : Fin n, a*f (x i)) ≤ ∏ i, g (x i) :=
    prod_le_prod (fun i _ => mul_nonneg ha.le (hf _)) (fun i _ => h _)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using e

/-- A sufficient tail assumption weaker than the exponential bound in the proof.
At event e(R), the density ratio is at most C/(1+tR²) on the tested set. -/
theorem tail_event (d : Densities P I f g) (e : ℝ → S)
    (C t : ℝ) (ht : 0 < t)
    (pos : ∀ R, 0 < R → 0 < P.p (e R))
    (tail : ∀ R, 0 < R → ∀ x, 0 < d.test (e R) x → (1+t*R^2)*g x ≤ C*f x)
    {a : ℝ} (ha : 0 < a) :
    ∃ u, P.q u < a * P.p u := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (C/(a*t)))
  have hN' : 1 < (N:ℝ) := (le_max_left _ _).trans_lt hN
  have hr : 0 < (N:ℝ) := by linarith
  have hm : C < N * (a*t) :=
    (div_lt_iff₀ (mul_pos ha ht)).mp ((le_max_right _ _).trans_lt hN)
  have hc : C < (1+t*(N:ℝ)^2)*a := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) (mul_pos ha ht).le]
  let u := e (N:ℝ)
  have h₁ : (1+t*(N:ℝ)^2)*P.q u ≤ C*P.p u := by
    rw [d.eval1,d.eval0,← I.scale _ _ (d.ok1 u),← I.scale _ _ (d.ok0 u)]
    apply I.mono _ _ (I.closed _ _ (d.ok1 u)) (I.closed _ _ (d.ok0 u))
    intro x
    rcases (d.nonneg u x).eq_or_lt with h|h
    · simp [← h]
    · rw [mul_left_comm,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (tail _ hr x h) h.le
  have h₂ := h₁.trans_lt (mul_lt_mul_of_pos_right hc (pos _ hr))
  rw [mul_assoc (1+t*(N:ℝ)^2) a] at h₂
  exact ⟨u,lt_of_mul_lt_mul_left h₂ (by positivity)⟩

/-- For a narrower Gaussian target projection, the quadratic coefficient is positive. -/
theorem shrink {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    0 < (1/u^2-1/v^2)/2 := by
  have e : u^2 < v^2 := by nlinarith
  exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) e)) (by norm_num)

theorem finite_obstruction {n : ℕ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, a*f x ≤ g x)
    (J : PositiveIntegral (Fin n → X))
    (src : Densities P J (fun y => ∏ i, f (y i)) (fun y => ∏ i, g (y i)))
    {Q : Law E} {I' : PositiveIntegral Y} {f' g' : Y → ℝ}
    (d : Densities Q I' f' g') (e : ℝ → E) (C t : ℝ) (ht : 0 < t)
    (pos : ∀ R, 0 < R → 0 < Q.p (e R))
    (tail : ∀ R, 0 < R → ∀ y, 0 < d.test (e R) y → (1+t*R^2)*g' y ≤ C*f' y) :
    0 < deficiency P Q ∧ best P (a^n) = success P (a^n) P.never ∧
    best P (a^n) < best Q (a^n) := by
  have han : 0 < a^n := pow_pos ha n
  obtain ⟨u,hu⟩ := tail_event d e C t ht pos tail han
  have hdom := integrate_domination src (a^n) (replicas ha hf h)
  obtain ⟨hg,_,hdef,hs,_,_,hb⟩ := two_point P Q han hdom u hu
  exact ⟨hg.trans_le hdef,hs,(lt_add_of_pos_right _ hg).trans_le hb⟩

#print axioms finite_obstruction
#print axioms shrink
end Binary
