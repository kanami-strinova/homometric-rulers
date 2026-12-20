import NormalHermite
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J : Type} [Fintype I] {s : ℝ} {y : I → ℝ} {f : Fn I}
set_option maxHeartbeats 1000000

lemma all_shifts (h : I → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => f x^2) (law I)) :
    Integrable (fun x => f (x+h)) (law I) := by
  apply (Shift.shift_integrable h f hf).mpr
  have p := product_int 1 hf hi 0 h
  unfold integrand at p
  simpa [jetP,scaled,jet,W,Shift.L] using p

/-- Square integrability at a single centre makes the Gaussian smoothing
    an ordinary, finite integral at every centre. -/
theorem smoothed_integrable (hs : s ≠ 0) (hm : Measurable f)
    (hi : Integrable (fun x => (f (obs y s x))^2) (law I)) (h : I → ℝ) :
    Integrable (fun x => f (obs (y+h) s x)) (law I) := by
  have e : (fun x => f (obs (y+h) s x)) =
      (fun x => f (obs y s (x + fun i => h i/s))) := by
    funext x
    congr 1
    funext i
    simp only [obs,Pi.add_apply]
    field_simp
    ring
  rw [e]
  exact all_shifts _ (hm.comp (obs_meas y s)) hi

lemma actual_center (hm : Measurable f) (hi : Integrable (fun x => f x^2) (law I))
    (v : ℝ) :
    (∫ x, (f x - v)^2 ∂law I) =
      (expectation f - v)^2 + ∫ x, (f x - expectation f)^2 ∂law I := by
  let m := expectation f
  have i : Integrable f (law I) := by simpa using all_shifts 0 hm hi
  have z : (∫ x, f x - m ∂law I) = 0 := by
    rw [integral_sub i (integrable_const m)]
    simp [m,expectation]
  have p := shifted_integrable hm hi m
  have u : Integrable (fun x => 2*(m-v)*(f x-m)) (law I) :=
    (i.sub (integrable_const m)).const_mul _
  have b : Integrable (fun x => 2*(m-v)*(f x-m) + (f x-m)^2) (law I) := u.add p
  have eq (x : I → ℝ) : (f x-v)^2 =
      (m-v)^2 + (2*(m-v)*(f x-m) + (f x-m)^2) := by ring
  simp only [eq]
  rw [integral_add (integrable_const _) b,integral_add u p,integral_const_mul,z]
  simp [m]

/-- The zero-order squared error and all positive-order Hermite terms
    together fit inside the original risk, without a dimension factor. -/
theorem centered_hermite [Fintype J] (hs : 0 < s) (F : J → Fn I)
    (hm : ∀ i, Measurable (F i))
    (hi : ∀ i, Integrable (fun x => (F i (obs y s x))^2) (law I)) (v : J → ℝ) :
    (∑ i, (smoothedAt s y (F i) 0 - v i)^2) +
    (∑' j : ℕ, smoothEnergy s y F (j+1)) ≤
      ∫ x, ∑ i, (F i (obs y s x)-v i)^2 ∂law I := by
  let g : J → Fn I := fun i x => F i (obs y s x)
  let m := fun i => expectation (g i)
  have h (i : J) : Measurable (g i) := (hm i).comp (obs_meas y s)
  have eg (i : J) : smoothedAt s y (F i) 0 = m i := by
    rw [smoothedAt,add_zero]
    rfl
  simp only [eg]
  refine (add_le_add le_rfl (hermite_actual hs F hm hi m).2).trans_eq ?_
  have ok (a : J → ℝ) : (∫ x, ∑ i, (g i x-a i)^2 ∂law I) =
      ∑ i, ∫ x, (g i x-a i)^2 ∂law I :=
    integral_finset_sum _ (fun i _ => shifted_integrable (h i) (hi i) (a i))
  change _ + (∫ x, ∑ i, (g i x-m i)^2 ∂law I) = ∫ x, ∑ i, (g i x-v i)^2 ∂law I
  rw [ok m,ok v,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (actual_center (h i) (hi i) (v i)).symm

#print axioms smoothed_integrable
#print axioms centered_hermite
end PriorCheck.Wick