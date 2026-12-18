import Separation
namespace ThreeLag
open Finset
noncomputable section
variable {c v : ℝ} {D h : ℕ} {A B : Finset ℕ}

lemma singleSharp (cp : 0 < c) (cs : c^2 = 3) (vs : v^2 = 1/2) (s t u : ℝ) :
    2*s*t + 4*v*s*u ≤ c*(s^2+t^2+u^2) := by
  apply le_of_mul_le_mul_left _ cp
  have eq : c*(c*(s^2+t^2+u^2)) - c*(2*s*t + 4*v*s*u) =
      (c*t-s)^2 + (c*u - 2*v*s)^2 + (c^2-1-4*v^2)*s^2 := by ring
  rw [show c^2-1-4*v^2 = 0 by linarith] at eq
  linarith [sq_nonneg (c*t-s),sq_nonneg (c*u-2*v*s)]

lemma affine (cp : 0 < c) (cs : c^2 = 3) (vp : 0 < v) (vs : v^2 = 1/2) :
    0 < 4-2*c ∧ 4-2*c < 1 ∧ 0 < 2*v*(4-2*c) ∧
    2*v*(4-2*c) < c*(4-2*c) ∧ c*(4-2*c) < 1 ∧ 0 < 7-4*c ∧ 7-4*c ≤ 1/9 := by
  have p : 0 < 4-2*c := by nlinarith
  have vs' : 2*v < c := by nlinarith
  refine ⟨p, by nlinarith, mul_pos (by linarith) p,
    mul_lt_mul_of_pos_right vs' p, ?_, ?_, ?_⟩ <;> nlinarith

lemma sharpA (cp : 0 < c) (cs : c^2 = 3) (vp : 0 < v) (vs : v^2 = 1/2)
    (hl : D ≤ 2*h) (hh : h < D) (ht : D-h ≠ h)
    (ha : h ∉ A ∨ D-h ∉ A) (x : ℕ → ℝ) (hx : OnRuler A x) :
    (7-4*c) * energy D x ≤ form D h (4-2*c) (2*v*(4-2*c)) x := by
  obtain ⟨ap,_,bp,bl,_⟩ := affine cp cs vp vs
  have low := mul_le_mul_of_nonneg_left (energy_bound hl hh x (fun e => (ht e).elim))
    (mul_pos cp ap).le
  have mu := mul_le_mul_of_nonneg_left (mid_upper (D:=D) (h:=h) x) bp.le
  have mn := mul_le_mul_of_nonneg_right bl.le (mid_nonneg D h x)
  have ce := congrArg (fun z => z * energy D x) cs
  dsimp only at ce
  unfold core at low
  unfold form
  rw [split_lag hh]
  rcases ha with ha|ha
  · rw [hx _ ha] at low ⊢
    linarith only [ce, low, mu, mn,
      mul_le_mul_of_nonneg_left (singleSharp cp cs vs (x D) (x 0) (x (D-h))) ap.le]
  · rw [hx _ ha] at low ⊢
    linarith only [ce, low, mu, mn,
      mul_le_mul_of_nonneg_left (singleSharp cp cs vs (x 0) (x D) (x h)) ap.le]

/-- Sharp value in the paper, parameterized by the positive roots of 3 and 1/2. -/
theorem sharp_lower (cp : 0 < c) (cs : c^2 = 3) (vp : 0 < v) (vs : v^2 = 1/2)
    (ha : Normal A D) (hb : Normal B D) (hm : Homo A B D) (hc : ¬Congruent A B D) :
    Separates A B D (7-4*c) := by
  obtain ⟨h,hl,hh,lt⟩ := long_lag ha hb hm hc
  obtain ⟨ap,al,bp,bl,cl,_,gl⟩ := affine cp cs vp vs
  rcases attachment_cases lt with ⟨na,na',has⟩|⟨ht,na,has⟩
  · refine ⟨h,5/6,5/6,hl,hh,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · intro x hx
      have low := energy_bound hl hh x (fun _ => hx _ na)
      have nonneg : 0 ≤ energy D x := sum_nonneg fun _ _ => sq_nonneg _
      have g := mul_le_mul_of_nonneg_right gl nonneg
      unfold core at low
      unfold form
      rw [split_lag hh, hx _ na, hx _ na']
      rw [hx _ na, hx _ na'] at low
      linarith only [nonneg,g,low,mid_upper (D:=D) (h:=h) x, sq_nonneg (x 0-x D)]
    obtain ⟨y,hy,ey,y0,yd,ys⟩ := three_site hl hh hb has
    refine ⟨y,hy,by rw [ey]; norm_num,?_⟩
    unfold form
    rw [y0,yd,ey]
    linarith
  · refine ⟨h,4-2*c,2*v*(4-2*c),hl,hh,ap,al,bp,bl.trans cl,sharpA cp cs vp vs hl hh ht na,?_⟩
    obtain ⟨y,hy,ey,y0,yd,ys⟩ := four_site hl hh ht hb has v vp.le
    rw [vs] at ey
    refine ⟨y,hy,by rw [ey]; norm_num,?_⟩
    unfold form
    rw [y0,yd,ey]
    have ve := congrArg (fun z => (4-2*c)*z) vs
    dsimp only at ve
    linarith only [ve, mul_le_mul_of_nonneg_left ys bp.le]

#print axioms sharp_lower
end
end ThreeLag

