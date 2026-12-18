import Schedule
open Finset
noncomputable section
namespace Ranking
variable {ι : Type} {d c D J T : ℝ} {i m n : ℕ}

/-- Two competing components at one stage. The inputs are variational
bounds per component, bounds on contributions of other stages, and a
budget for thickening the convex set. They are NOT assumed to hold for
an arbitrary collection of observed Gaussian vectors. -/
structure Stage (R : ι → ℝ) (x y z : ι) (C : ℕ → ℝ)
    (d c J T : ℝ) (i m n : ℕ) (a b : ι → ℝ) (old later thick : ℝ) : Prop where
  hardX : (2/9)*T^2 ≤ a x
  hardY : (2/9)*T^2 ≤ b y
  easyY : a y ≤ 4
  zeroY : b y ≤ T^2
  easyZ : a z ≤ 4
  easyZ' : b z ≤ 4
  partA : ∀ u, d*w c J i*a u ≤ R u
  partB : ∀ u, d*w c J i/T*b u ≤ R u
  combine : ∀ u, R u ≤ d*(old+later+thick+w c J i*a u+w c J i/T*b u)
  past : old ≤ (c/n)*(∑ j ∈ range i, C j)
  future : later ≤ T^2*(1+1/T)*tail c J i m
  perturb : thick ≤ w c J (m-1)

theorem ordering {R : ι → ℝ} {x y z : ι} {C : ℕ → ℝ}
    {a b : ι → ℝ} {old later thick : ℝ}
    (s : Stage R x y z C d c J T i m n a b old later thick)
    (hd : 0 < d) (hc : 0 < c) (hD : 1 ≤ D) (hT : 50*D ≤ T)
    (hj : J = 100*T^2) (hi : i < m) (hn : 0 < n)
    (cost : J^i*(∑ j ∈ range i, C j) ≤ (n:ℝ)) :
    D*R y < R x ∧ D*R z < R y := by
  have ht : 2 ≤ T := by linarith
  have tp : 0 < T := by linarith
  have jp : 1 ≤ J := by nlinarith
  have j0 : 0 < J := lt_of_lt_of_le zero_lt_one jp
  let r := w c J i
  have hr : 0 < r := by unfold r w; positivity
  have o : old ≤ r := s.past.trans (prior_cost j0 hc.le C i n hn cost)
  have l : later ≤ r := s.future.trans (future_cost hc.le ht hj hi)
  have th : thick ≤ r := s.perturb.trans (div_le_div_of_nonneg_left hc.le
    (pow_pos j0 i) (pow_le_pow_right₀ jp (by omega : i ≤ m-1)))
  have aux (u : ι) {A B : ℝ} (ha : a u ≤ A) (hb : b u ≤ B) :
      R u ≤ d*(3*r+r*A+r/T*B) := by
    apply (s.combine u).trans
    apply mul_le_mul_of_nonneg_left _ hd.le
    change old + later + thick + r * a u + r / T * b u ≤ _
    linarith only [o,l,th,mul_le_mul_of_nonneg_left ha hr.le,
      mul_le_mul_of_nonneg_left hb (div_nonneg hr.le tp.le)]
  have ylow : d*r*((2/9)*T) ≤ R y := by
    refine le_trans ?_ (s.partB y)
    have e : d*r*((2/9)*T) = d*r/T*((2/9)*T^2) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left s.hardY (by change 0 ≤ d*r/T; positivity)
  have xlow : d*r*((2/9)*T^2) ≤ R x :=
    (mul_le_mul_of_nonneg_left s.hardX (mul_pos hd hr).le).trans (s.partA x)

  have yup : R y ≤ d*r*(T+7) := by
    refine (aux y s.easyY s.zeroY).trans (le_of_eq ?_)
    field_simp
    ring
  have zup : R z ≤ d*r*9 := by
    refine (aux z s.easyZ s.easyZ').trans ?_
    have he : r/T*4 ≤ 2*r := by
      rw [div_mul_eq_mul_div,div_le_iff₀ tp]
      nlinarith
    linarith only [mul_le_mul_of_nonneg_left he hd.le]
  have dp : 0 ≤ D := by linarith
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left yup dp)
      (lt_of_lt_of_le ?_ xlow)
    rw [←mul_assoc, mul_comm D (d*r),mul_assoc]
    apply mul_lt_mul_of_pos_left _ (mul_pos hd hr)
    nlinarith [mul_le_mul_of_nonneg_right hT tp.le]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left zup dp)
      (lt_of_lt_of_le ?_ ylow)
    rw [←mul_assoc,mul_comm D (d*r),mul_assoc]
    apply mul_lt_mul_of_pos_left _ (mul_pos hd hr)
    linarith

#print axioms ordering
end Ranking
