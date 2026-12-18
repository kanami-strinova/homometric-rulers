import Endpoints
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A direct quadratic-form separation. All vectors use zero extension from
their respective rulers. No eigenvalue or graph hypotheses are assumed. -/
open Finset
noncomputable section
namespace ThreeLag
variable {D h : ℕ} {A B : Finset ℕ}

def OnRuler (A : Finset ℕ) (x : ℕ → ℝ) := ∀ i, i ∉ A → x i = 0
def energy (D : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range (D+1), (x i)^2
def lagSum (D h : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range (D-h+1), x i * x (i+h)
/-- Quadratic form of I - a E_D - b E_h in the interval [0,D]. -/
def form (D h : ℕ) (a b : ℝ) (x : ℕ → ℝ) :=
  energy D x - 2*a*x 0*x D - 2*b*lagSum D h x
def middle (D h : ℕ) := (range (D-h)).filter fun i => 0 < i
@[simp] lemma mem_middle {i : ℕ} : i ∈ middle D h ↔ 0 < i ∧ i < D-h := by
  simp only [middle,mem_filter,mem_range,and_comm]
def midEnergy (D h : ℕ) (x : ℕ → ℝ) :=
  ∑ i ∈ middle D h, ((x i)^2 + (x (i+h))^2)
def midSum (D h : ℕ) (x : ℕ → ℝ) := ∑ i ∈ middle D h, x i*x (i+h)
def core (D h : ℕ) (x : ℕ → ℝ) :=
  (x 0)^2 + (x D)^2 + (x h)^2 + (x (D-h))^2

lemma split_lag (hh : h < D) (x : ℕ → ℝ) :
    lagSum D h x = x 0*x h + x (D-h)*x D + midSum D h x := by
  have eq : range (D-h+1) = insert 0 (insert (D-h) (middle D h)) := by
    ext i
    simp only [mem_range,mem_insert,mem_middle]
    omega
  unfold lagSum midSum
  rw [eq,sum_insert (by simp only [mem_insert,mem_middle]; omega),sum_insert (by simp only [mem_insert,mem_middle]; omega),
      zero_add, Nat.sub_add_cancel (by omega : h ≤ D)]
  ring

/-- For strictly long lags all edges other than the two possible endpoint
attachments form a disjoint matching, also disjoint from the four core sites.
At the midpoint the repeated coordinate contributes one extra square. -/
lemma extra_bound (hl : D ≤ 2*h) (hh : h < D) (x : ℕ → ℝ) :
    core D h x + midEnergy D h x ≤ energy D x + (if D-h = h then (x h)^2 else 0) := by
  let L := middle D h
  let R := L.image (· + h)
  let U := L ∪ R
  have mem : ∀ i ∈ U, (0 < i ∧ i < D-h) ∨ (h < i ∧ i < D) := by
    intro i hi
    rcases mem_union.mp hi with m|m
    · exact Or.inl (mem_middle.mp m)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      have := mem_middle.mp hj
      right
      omega
  have disj : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    have := mem_middle.mp hi
    omega
  have mass : ∑ i ∈ U, (x i)^2 = midEnergy D h x := by
    unfold U R midEnergy
    rw [sum_union disj,sum_image (by intros; omega),sum_add_distrib]
  let T := insert 0 (insert D (insert h (insert (D-h) U)))
  have hT : T ⊆ range (D+1) := by
    intro i hi
    simp only [T,mem_insert] at hi
    rw [mem_range]
    by_cases hi' : i ∈ U
    · have := mem i hi'
      omega
    rcases hi with hi|hi|hi|hi|hi <;> first | omega | exact (hi' hi).elim
  have e1 : 0 ∉ insert D (insert h (insert (D-h) U)) := by
    simp only [mem_insert]
    rintro (hh|hh|hh|hh)
    · omega
    · omega
    · omega
    · have := mem 0 hh
      omega
  have e2 : D ∉ insert h (insert (D-h) U) := by
    simp only [mem_insert]
    rintro (hh|hh|hh)
    · omega
    · omega
    · have := mem D hh
      omega
  have e3 : h ∉ U := by
    intro h'
    have := mem h h'
    omega
  have e4 : D-h ∉ U := by
    intro h'
    have := mem (D-h) h'
    omega
  have p : (∑ i ∈ T, (x i)^2) ≤ energy D x :=
    sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)
  unfold T at p
  rw [sum_insert e1, sum_insert e2] at p
  unfold core
  by_cases e : D-h = h
  · rw [e,insert_idem,sum_insert e3, mass] at p
    rw [if_pos e, e]
    linarith
  · rw [sum_insert (by simp [e, e3, Ne.symm e]),sum_insert e4,mass] at p
    rw [if_neg e]
    linarith

lemma energy_bound (hl : D ≤ 2*h) (hh : h < D) (x : ℕ → ℝ)
    (he : D-h = h → x h = 0) :
    core D h x + midEnergy D h x ≤ energy D x := by
  have p := extra_bound hl hh x
  split_ifs at p with hmid
  · rw [he hmid] at p
    linarith
  · simpa only [add_zero] using p

lemma mid_upper (x : ℕ → ℝ) :
    2 * midSum D h x ≤ midEnergy D h x := by
  unfold midSum midEnergy
  rw [mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - x (i+h))]

lemma mid_nonneg (D h : ℕ) (x : ℕ → ℝ) :
    0 ≤ midEnergy D h x :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma single (s t u : ℝ) :
    s*t + 3/2*s*u ≤ 31/32*(s^2+t^2+u^2) := by
  nlinarith [sq_nonneg (3*s-5*t),sq_nonneg (4*s-5*u),sq_nonneg s,sq_nonneg t,sq_nonneg u]

lemma zero_bound (hl : D ≤ 2*h) (hh : h < D)
    (ha : h ∉ A) (ha' : D-h ∉ A) (x : ℕ → ℝ) (hx : OnRuler A x) :
    energy D x / 32 ≤ form D h (4/5) (4/5) x := by
  have low := energy_bound hl hh x (fun _ => hx _ ha)
  unfold core at low
  unfold form
  rw [split_lag hh, hx _ ha, hx _ ha']
  rw [hx _ ha, hx _ ha'] at low
  nlinarith [mid_upper (D:=D) (h:=h) x,mid_nonneg D h x,sq_nonneg (x 0-x D),
    sq_nonneg (x 0),sq_nonneg (x D)]

lemma one_bound (hl : D ≤ 2*h) (hh : h < D) (ht : D-h ≠ h)
    (ha : h ∉ A ∨ D-h ∉ A) (x : ℕ → ℝ) (hx : OnRuler A x) :
    energy D x / 32 ≤ form D h (1/2) (3/4) x := by
  have low := energy_bound hl hh x (fun e => (ht e).elim)
  have mu := mid_upper (D:=D) (h:=h) x
  have mn := mid_nonneg D h x
  unfold core at low
  unfold form
  rw [split_lag hh]
  rcases ha with ha|ha
  · rw [hx _ ha] at low ⊢
    linarith [single (x D) (x 0) (x (D-h))]
  · rw [hx _ ha] at low ⊢
    linarith [single (x 0) (x D) (x h)]


lemma extra_le (hl : D ≤ 2*h) (hh : h < D) (x : ℕ → ℝ) :
    core D h x + midEnergy D h x + ((x 0)^2+(x D)^2) ≤ 2*energy D x := by
  have sub : ({0,D,h} : Finset ℕ) ⊆ range (D+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  have p : ∑ i ∈ ({0,D,h} : Finset ℕ), (x i)^2 ≤ energy D x :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton] at p
  have m := extra_bound hl hh x
  split_ifs at m <;> linarith [sq_nonneg (x h)]

lemma product_est {a c : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) (x y : ℝ) :
    2*a*x*y ≤ c*(x^2+y^2) ∧ -(2*a*x*y) ≤ c*(x^2+y^2) := by
  have eh := mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg x) (sq_nonneg y))
  constructor
  · linarith only [eh, mul_nonneg ha (sq_nonneg (x-y))]
  · linarith only [eh, mul_nonneg ha (sq_nonneg (x+y))]

/-- Full interval quadratic operator bound, with uniform constant 1+2 max(a,b) < 3. -/
theorem op_bound (hl : D ≤ 2*h) (hh : h < D) {a b : ℝ} (ap : 0 < a) (al : a < 1)
    (bp : 0 < b) (bl : b < 1) :
    ∃ C : ℝ, C < 3 ∧ ∀ x, -C * energy D x ≤ form D h a b x ∧ form D h a b x ≤ C * energy D x := by
  let c := max a b
  have ac : a ≤ c := le_max_left _ _
  have bc : b ≤ c := le_max_right _ _
  have cl : c < 1 := max_lt al bl
  refine ⟨1+2*c, by linarith, ?_⟩
  intro x
  have e := mul_le_mul_of_nonneg_left (extra_le hl hh x) (ap.le.trans ac)
  have e0 := product_est ap.le ac (x 0) (x D)
  have e1 := product_est bp.le bc (x 0) (x h)
  have e2 := product_est bp.le bc (x (D-h)) (x D)
  have mp : 2*b*midSum D h x ≤ c*midEnergy D h x := by
    unfold midSum midEnergy
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [(product_est bp.le bc (x i) (x (i+h))).1]
  have mn : (-2*b)*midSum D h x ≤ c*midEnergy D h x := by
    unfold midSum midEnergy
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [(product_est bp.le bc (x i) (x (i+h))).2]
  unfold form
  unfold core at e
  rw [split_lag hh]
  have en : 0 ≤ energy D x := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · linarith only [en,e,e0.1,e1.1,e2.1,mp]
  · linarith only [e,e0.2,e1.2,e2.2,mn]

#print axioms op_bound
end ThreeLag

