import GaussianMaximum
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A : Type} [Fintype A]
abbrev Space (I : Type) := I → ℝ
def dot (x y : Space I) := ∑ i, x i*y i
def norm (x : Space I) := ∑ i, (x i)^2
def err (x y : Space I) := ∑ i, (x i-y i)^2

def Hull (v : A → Space I) (x : Space I) : Prop :=
  ∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    ∀ i, x i = ∑ a, p a * v a i

variable {v : A → Space I} {x y : Space I} {b : ℝ}

omit [Fintype I] in
lemma vertex (v : A → Space I) (a : A) : Hull v (v a) := by
  classical
  exact ⟨fun j => if j=a then 1 else 0, fun _ => by dsimp;split <;> norm_num,
    by simp,by intro i; simp [ite_mul]⟩

def mix (x y : Space I) (t : ℝ) : Space I := fun i => (1-t)*x i + t*y i
omit [Fintype I] in
lemma convex (hx : Hull v x) (hy : Hull v y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Hull v (mix x y t) := by
  obtain ⟨p,hp,p1,e⟩ := hx
  obtain ⟨q,hq,q1,f⟩ := hy
  refine ⟨fun a => (1-t)*p a+t*q a,fun a =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp a)) (mul_nonneg ht (hq a)),?_,?_⟩
  · rw [sum_add_distrib,←mul_sum,←mul_sum,p1,q1];ring
  · intro i; simp only [mix,e,f,add_mul,mul_assoc,mul_sum,sum_add_distrib]

omit [Fintype I] in
lemma coord_le (hx : Hull v x) (h : ∀ a i, |v a i| ≤ b) (i : I) : |x i| ≤ b := by
  obtain ⟨p,hp,p1,e⟩ := hx
  rw [e]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have u : ∑ a, p a*b = b := by rw [←sum_mul,p1,one_mul]
  conv_rhs => rw [←u]
  exact sum_le_sum fun a _ => by
    rw [abs_mul,abs_of_nonneg (hp a)]
    exact mul_le_mul_of_nonneg_left (h a i) (hp a)

lemma linear (hx : Hull v x) (z : Space I) {B : ℝ} (h : ∀ a, dot z (v a) ≤ B) :
    dot z x ≤ B := by
  obtain ⟨p,hp,p1,e⟩ := hx
  have d : dot z x = ∑ a, p a*dot z (v a) := by
    simp only [dot,e,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [d]
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp a)) ?_
  rw [←sum_mul,p1,one_mul]

lemma flip_dot (z x : Space I) : dot (fun i => -z i) x = -dot z x := by
  simp [dot,neg_mul]

lemma envelope (hx : Hull v x) (z : Space I) {B : ℝ} (h : ∀ a, |dot z (v a)| ≤ B) :
    |dot z x| ≤ B := by
  have a := linear hx (fun i => -z i)
    (B:=B) (fun j => by rw [flip_dot];exact (neg_le_abs _).trans (h j))
  rw [flip_dot] at a
  exact abs_le.mpr ⟨by linarith,linear hx z fun j => (le_abs_self _).trans (h j)⟩

lemma cost_le (hx : Hull v x) (h : ∀ a, norm (v a) ≤ b) : norm x ≤ b := by
  have hx' := linear hx x (B:=(norm x+b)/2) (fun a => by
    have k : 2*dot x (v a) ≤ norm x + norm (v a) := by
      unfold norm dot
      rw [mul_sum,←sum_add_distrib]
      exact sum_le_sum fun i _ => by linarith [sq_nonneg (x i - v a i)]
    linarith [h a])
  have e : dot x x = norm x := by simp [dot,norm,sq]
  linarith

#print axioms cost_le
end LinearCode.Gauss
