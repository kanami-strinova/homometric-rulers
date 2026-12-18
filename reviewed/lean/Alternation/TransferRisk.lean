import RadialLoss
noncomputable section
namespace Ranking.Thickening
variable {r w σ H d t : ℝ}

/-- H can be any nonnegative upper bound for √(n_last * p_star).
    No dependence on the ambient dimension enters this choice. -/
def radius (r w σ H : ℝ) : ℝ := min (r/4) (w/(4 + 4 * (1 + σ⁻¹) * H))
def tvCost (σ H t : ℝ) := (1 + σ⁻¹) * t * H

theorem charge (hr : 0 < r) (hw : 0 < w) (hs : 0 < σ) (hh : 0 ≤ H) :
    let τ := radius r w σ H
    0 < τ ∧ τ ≤ r/4 ∧ 4*τ + 4*tvCost σ H τ ≤ w := by
  dsimp only
  have pos : 0 < 4 + 4 * (1 + σ⁻¹) * H := by positivity
  have a : radius r w σ H ≤ w/(4 + 4 * (1 + σ⁻¹) * H) := min_le_right .. 
  refine ⟨lt_min (by positivity) (div_pos hw pos),min_le_left ..,?_⟩
  unfold tvCost
  linarith only [(le_div_iff₀ pos).mp a]

/-- Pinsker and the indicated KL upper bound suffice. These inequalities
    are hypotheses about the observed marginal, not about a larger sample. -/
lemma covariance_tv {δ kl n p : ℝ} (ht : 0 ≤ t) (hs : 0 < σ) (hh : 0 ≤ H)
    (samples : n*p ≤ H^2) (pinsker : 2*δ^2 ≤ kl)
    (cov : kl ≤ n*p*t^2) : δ ≤ tvCost σ H t := by
  have a : δ ≤ t*H := by
    have b := mul_le_mul_of_nonneg_right samples (sq_nonneg t)
    have c : 0 ≤ t*H := by positivity
    nlinarith [sq_nonneg δ]
  apply a.trans
  unfold tvCost
  linarith only [mul_nonneg (inv_nonneg.mpr hs.le) (mul_nonneg ht hh)]

lemma shift_tv {δ kl n p : ℝ} (ht : 0 ≤ t) (hs : 0 < σ) (hh : 0 ≤ H)
    (samples : n*p ≤ H^2) (pinsker : 2*δ^2 ≤ kl)
    (shift : kl ≤ n*p*t^2/(2*σ^2)) : δ ≤ tvCost σ H t := by
  have a : δ*σ ≤ t*H := by
    have b := mul_le_mul_of_nonneg_right samples (sq_nonneg t)
    have c : 0 ≤ t*H := by positivity
    have q := (le_div_iff₀ (by positivity : 0 < 2*σ^2)).mp (pinsker.trans shift)
    nlinarith [sq_nonneg (δ*σ)]
  have u := (le_div_iff₀ hs).mpr a
  rw [div_eq_mul_inv] at u
  unfold tvCost
  linarith only [u,mul_nonneg ht hh]

/-- Bounded-test form of the one-sided total variation comparison.
    The integral is only used on functions certified by the caller.
    In a Gaussian application these must be measurable and integrable. -/
structure Law (Ω : Type) where
  ok : (Ω → ℝ) → Prop
  avg : (Ω → ℝ) → ℝ
  compare : ∀ {f g : Ω → ℝ}, ok f → ok g → ∀ u : ℝ, (∀ x, f x ≤ g x + u) →
    avg f ≤ avg g + u

variable {Ω I : Type} [Fintype I]

def TV (P Q : Law Ω) (δ : ℝ) : Prop :=
  ∀ f : Ω → ℝ, P.ok f → Q.ok f → ∀ M : ℝ, 0 ≤ M →
    (∀ x, 0 ≤ f x ∧ f x ≤ M) → Q.avg f ≤ P.avg f + M*δ

def errors (f : Ω → Arr I) (b : Arr I) : Ω → ℝ := fun x => loss (f x) b
def clipped (d : ℝ) (f : Ω → Arr I) : Ω → Arr I := fun x => clip d (f x)

/-- A single rule is clipped once for all thickened targets. No assumptions
    on the ignored coordinates of either distribution are used. -/
theorem transfer {a b : Arr I} {P Q : Law Ω} {δ : ℝ}
    (f : Ω → Arr I) (hd : 0 < d) (ha : energy a ≤ d) (hb : energy b ≤ d)
    (ht : 0 < t) (dist : loss a b ≤ d*t^2)
    (tv : TV P Q δ) (budget : 4*t + 4*δ ≤ w)
    (orig : P.ok (errors f a)) (p : P.ok (errors (clipped d f) a))
    (q : Q.ok (errors (clipped d f) a)) (q' : Q.ok (errors (clipped d f) b)) :
    Q.avg (errors (clipped d f) b) ≤ P.avg (errors f a) + d*w := by
  have one := P.compare p orig 0 (fun x => by
    rw [add_zero]; exact (clip_ok (f x) hd ha).2)
  have two := tv _ p q (4*d) (by positivity)
    (fun x => ⟨loss_nn _ _,loss_cap (clip_ok (f x) hd ha).1 ha⟩)
  have three := Q.compare q' q (4*d*t)
    (fun x => loss_change (clip_ok (f x) hd ha).1 ha hb ht dist)
  linarith only [one,two,three,mul_le_mul_of_nonneg_left budget hd.le]

#print axioms charge
#print axioms covariance_tv
#print axioms shift_tv
#print axioms transfer
end Ranking.Thickening
