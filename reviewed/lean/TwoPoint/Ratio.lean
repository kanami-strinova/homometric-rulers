import Density
namespace Binary
variable {X : Type} [Sub X]
structure Quadratic (X : Type) [Sub X] (dot : X → X → ℝ) where
  form : X → X → ℝ
  inv : X → X
  solve : ∀ x z, form (inv x) z = dot x z
  nonneg : ∀ z, 0 ≤ form z z
  diff : ∀ u v, form (u-v) (u-v) = form u u - 2*form u v + form v v

variable {dot : X → X → ℝ}
theorem inverse_order (A B : Quadratic X dot)
    (ord : ∀ z, A.form z z ≤ B.form z z) (x : X) :
    dot x (B.inv x) ≤ dot x (A.inv x) := by
  have e := A.nonneg (A.inv x - B.inv x)
  rw [A.diff,A.solve,A.solve] at e
  have h := ord (B.inv x)
  rw [B.solve] at h
  linarith

structure Exponential where
  val : ℝ → ℝ
  add : ∀ x y, val (x+y) = val x * val y
  linear : ∀ x, 1 + x ≤ val x
  pos : ∀ x, 0 < val x

noncomputable def density (ex : Exponential) (A : Quadratic X dot) (c : ℝ) (x : X) :=
  c * ex.val (-(dot x (A.inv x))/2)

lemma source_ratio (ex : Exponential) (A B : Quadratic X dot)
    (ord : ∀ z, A.form z z ≤ B.form z z) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x : X) :
    (d/c) * density ex A c x ≤ density ex B d x := by
  let u := dot x (A.inv x)
  let v := dot x (B.inv x)
  have hv : 1 ≤ ex.val ((u-v)/2) := by
    have h : v ≤ u := inverse_order A B ord x
    linarith [ex.linear ((u-v)/2)]
  change d/c * (c*ex.val (-u/2)) ≤ d*ex.val (-v/2)
  rw [←mul_assoc,div_mul_cancel₀ d hc.ne',show -v/2 = -u/2 + (u-v)/2 by ring,ex.add]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (ex.pos _).le hv) hd.le

noncomputable def projection (ex : Exponential) (c s y : ℝ) :=
  (c/s) * ex.val (-y^2/(2*s^2))

theorem target_ratio (ex : Exponential) {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : u < v)
    (R y : ℝ) (hR : 0 < R) (hy : R < |y|) :
    (1+(1/u^2-1/v^2)/2*R^2)*projection ex c u y ≤ (v/u)*projection ex c v y := by
  have hv' : 0 < v := hu.trans hv
  let t := (1/u^2-1/v^2)/2
  have ht : 0 < t := shrink hu hv
  have hm : R^2 < y^2 := by
    have h : R^2 < |y|^2 := pow_lt_pow_left₀ hy hR.le (by decide)
    simpa using h
  have hg : 1+t*R^2 ≤ ex.val (t*y^2) := by
    linarith [mul_le_mul_of_nonneg_left hm.le ht.le,ex.linear (t*y^2)]
  have he : -y^2/(2*v^2) = t*y^2 + -y^2/(2*u^2) := by
    unfold t
    field_simp
    ring
  unfold projection
  rw [he,ex.add]
  have he' : v/u*(c/v) = c/u := by field_simp; ring
  rw [← mul_assoc (v/u),he',mul_left_comm (c/u)]
  exact mul_le_mul_of_nonneg_right hg (mul_pos (div_pos hc hu) (ex.pos _)).le

#print axioms source_ratio
#print axioms target_ratio
end Binary

