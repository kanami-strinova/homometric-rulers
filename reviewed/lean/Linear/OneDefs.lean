import GaussianExpectation
namespace LinearCode.Gauss
inductive Uni : (ℝ → ℝ) → Prop
  | mon (k : ℕ) : Uni (fun t => t^k)
  | add {f g} : Uni f → Uni g → Uni (fun t => f t + g t)
  | scale (r : ℝ) {f} : Uni f → Uni (fun t => r*f t)

structure OneMoments (A : (ℝ → ℝ) → ℝ) : Prop where
  mon (k : ℕ) : A (fun t => t^k) = scalar k
  add {f g} : Uni f → Uni g → A (fun t => f t + g t) = A f + A g
  scale (r : ℝ) {f} : Uni f → A (fun t => r*f t) = r*A f
  mono {f g} : (∀ t, 0 ≤ f t) → Uni g → (∀ t, f t ≤ g t) → A f ≤ A g
  nn {f} : (∀ t, 0 ≤ f t) → 0 ≤ A f
end LinearCode.Gauss