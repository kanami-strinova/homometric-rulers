import Nine
import Exact
namespace ThreeLag
open Finset
noncomputable section
variable {h D : ℕ} {B : Finset ℕ} {a b g t : ℝ}

/-- A quadratic test of the three vertices in B that touch the diameter
controls a²+b², with the coefficients allowed to have either sign. -/
lemma test_star (hl : D < 2*h) (hh : h < D) (hb : Normal B D) (has : h ∈ B ∨ D-h ∈ B)
    (good : ∀ x, OnRuler B x → g * energy D x ≤ form D h a b x)
    (t : ℝ) : g*(t^2+a^2+b^2) ≤ (t^2+a^2+b^2) - 2*t*(a^2+b^2) := by
  obtain ⟨k,hk,ek⟩ : ∃ k ∈ B, k = h ∨ k = D-h := by
    rcases has with m|m
    · exact ⟨h,m,Or.inl rfl⟩
    · exact ⟨D-h,m,Or.inr rfl⟩
  let s := if k = h then t else a
  let u := if k = h then a else t
  let T : Finset ℕ := {0,D,k}
  let x : ℕ → ℝ := fun i => if i = 0 then s else if i = D then u else if i = k then b else 0
  have x0 : x 0 = s := by simp [x]
  have xd : x D = u := by simp [x,show D ≠ 0 by omega]
  have xk : x k = b := by simp [x,show k ≠ 0 by omega,show k ≠ D by omega]
  have zero : ∀ i, i ∉ T → x i = 0 := by
    intro i hi
    simp only [T, mem_insert,mem_singleton,not_or] at hi
    simp [x,hi.1,hi.2.1,hi.2.2]
  have hx : OnRuler B x := by
    intro i hi
    apply zero
    simp only [T,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact hi hb.1
    · exact hi hb.2.1
    · exact hi hk
  have ey : energy D x = s^2+u^2+b^2 := by
    unfold energy
    have sub : T ⊆ range (D+1) := by
      intro i hi
      simp only [T,mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    rw [← sum_subset sub (fun i _ hi => by rw [zero i hi]; norm_num)]
    unfold T
    rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton,x0,xd,xk]
    ring
  have mid : midSum D h x = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_middle.mp hi
    rw [zero i (by simp only [T,mem_insert,mem_singleton]; omega),zero_mul]
  have test := good x hx
  unfold form at test
  rw [ey,split_lag hh,x0,xd,mid] at test
  rcases ek with e|e
  · rw [e] at xk
    rw [xk,zero (D-h) (by simp only [T,mem_insert,mem_singleton]; omega)] at test
    simp only [s,u,if_pos e] at test
    linarith only [test]
  · rw [e] at xk
    rw [xk,zero h (by simp only [T,mem_insert,mem_singleton]; omega)] at test
    simp only [s,u,if_neg (show k ≠ h by omega)] at test
    linarith only [test]

lemma path_bound (ht : 0 < t) (norm : 4*(a^2+b^2) ≤ 3*t^2) (x y z w : ℝ) :
    2*a*x*y + 2*b*(x*z+w*y) ≤ t*(x^2+y^2+z^2+w^2) := by
  let r := x^2+y^2
  let s := z^2+w^2
  have non : 0 ≤ r+s := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have cs : 3*((x*y)^2+(x*z+w*y)^2) ≤ (r+s)^2 := by
    unfold r s
    linarith only [sq_nonneg (x^2-y^2), sq_nonneg (x*w-y*z),
      sq_nonneg (x^2+y^2-2*(z^2+w^2))]
  have n1 := mul_le_mul_of_nonneg_right norm (sq_nonneg (r+s))
  have n2 := mul_le_mul_of_nonneg_left cs (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have n3 := sq_nonneg (a*(x*z+w*y) - b*(x*y))
  have sq : (2*a*x*y + 2*b*(x*z+w*y))^2 ≤ (t*(r+s))^2 := by
    linarith only [n1,n2,n3]
  have nn := mul_nonneg ht.le non
  rw [add_assoc (x^2+y^2)]
  change _ ≤ t*(r+s)
  nlinarith only [sq,nn]

lemma all_bound (hl : D < 2*h) (hh : h < D) (ht : 0 < t)
    (norm : 4*(a^2+b^2) ≤ 3*t^2) (x : ℕ → ℝ) :
    (1-t) * energy D x ≤ form D h a b x := by
  have mid : 2*b*midSum D h x ≤ t*midEnergy D h x := by
    unfold midSum midEnergy
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    have tb : 0 ≤ t+b := by nlinarith only [norm,ht,sq_nonneg a]
    have tb' : 0 ≤ t-b := by nlinarith only [norm,ht,sq_nonneg a]
    linarith only [mul_nonneg tb (sq_nonneg (x i - x (i+h))),
      mul_nonneg tb' (sq_nonneg (x i + x (i+h)))]
  have p := path_bound ht norm (x 0) (x D) (x h) (x (D-h))
  have low := mul_le_mul_of_nonneg_left (energy_bound hl.le hh x (by intro; omega)) ht.le
  unfold form
  rw [split_lag hh]
  unfold core at low
  linarith only [mid,p,low]


namespace Nine

theorem every_long : ∀ h ∈ range 13, 13 ≤ 2*h → h ∈ Nine.B ∨ 13-h ∈ Nine.B := by decide +kernel

/-- In the reverse direction for the paper's nine-site pair, no unit-diagonal
test on the diameter plus one long lag can exceed the proposed sharp value.
There are no coefficient sign restrictions. -/
theorem upper {c : ℝ} (cp : 0 < c) (cs : c^2 = 3)
    (hl : 13 ≤ 2*h) (hh : h < 13)
    (good : ∀ x, OnRuler Nine.B x → g * energy 13 x ≤ form 13 h a b x)
    (bad : ∃ y, OnRuler A y ∧ 0 < energy 13 y ∧ form 13 h a b y ≤ -g * energy 13 y) :
    g ≤ 7-4*c := by
  by_contra! larger
  let d := (g+(7-4*c))/2
  have dg : d < g := by unfold d; linarith
  have dl : 7-4*c < d := by unfold d; linarith
  have gp : 0 < 7-4*c := by nlinarith
  have tp : 0 < 1+d := by linarith
  let u := c*(1+d)/2
  have up : 0 < u := half_pos (mul_pos cp tp)
  have ul : 1-g < u := by
    unfold u
    linarith [mul_pos cp (sub_pos.mpr dl)]
  have hh' : 13 < 2*h := by omega
  have e := test_star hh' hh normal.2 (every_long h (mem_range.mpr hh) hl) good u
  have lt : a^2+b^2 < u^2 := by
    by_contra! large
    have hp : 0 < u^2 + a^2 + b^2 :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos up) (sq_nonneg _))
        (sq_nonneg _)
    linarith only [e, mul_lt_mul_of_pos_right ul hp, mul_le_mul_of_nonneg_left large up.le]
  have norm : 4*(a^2+b^2) ≤ 3*(1+d)^2 := by
    have eq : 4*u^2 = 3*(1+d)^2 := by
      unfold u
      rw [div_pow,mul_pow,cs]
      ring
    linarith
  obtain ⟨y,_,ep,fy⟩ := bad
  linarith only [fy,all_bound hh' hh tp norm y,mul_lt_mul_of_pos_right dg ep]

end Nine

theorem sharp_two_way {A : Finset ℕ} {c v : ℝ} (cp : 0 < c) (cs : c^2 = 3) (vp : 0 < v) (vs : v^2 = 1/2)
    (ha : Normal A D) (hb : Normal B D) (hm : Homo A B D) (hc : ¬Congruent A B D) :
    Separates A B D (7-4*c) ∧ Separates B A D (7-4*c) := by
  refine ⟨sharp_lower cp cs vp vs ha hb hm hc,
    sharp_lower cp cs vp vs hb ha (fun i hi => (hm i hi).symm) ?_⟩
  rintro (e|e)
  · exact hc (.inl fun i hi => (e i hi).symm)
  apply hc
  right
  intro i hi
  have eq := e (D-i) (by omega)
  rw [show D-(D-i)=i by omega] at eq
  exact eq.symm

#print axioms Nine.upper
#print axioms sharp_two_way
end
end ThreeLag

