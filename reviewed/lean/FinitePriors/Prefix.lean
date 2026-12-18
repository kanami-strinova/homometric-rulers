import Triangle
open Finset
noncomputable section
namespace PriorCheck

/-- Signed binomial coefficients, extended by zero above the diagonal. -/
def coeff (h j : ℕ) := (-1 : ℝ)^(h-j) * h.choose j

lemma choose_total (d : ℕ) :
    (∑ i ∈ range (d+1), (d.choose i : ℝ)) = 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one]
    have eq := sum_range_succ' (fun i => (d.choose i : ℝ)) (d+1)
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : d < d+1)] at eq
    simp only [Nat.cast_zero, add_zero, Nat.choose_zero_right, Nat.cast_one] at eq
    rw [pow_succ]
    linarith

lemma choose_bound {k j : ℕ} (hj : j ≤ k) : (k.choose j : ℝ) ≤ 2^k := by
  rw [← choose_total]
  exact single_le_sum (f := fun i => (k.choose i : ℝ)) (fun _ _ => by positivity)
    (mem_range.mpr (by omega : j < k+1))

lemma invert_entry (k j : ℕ) (hj : j ≤ k) :
    (∑ h ∈ range (k+1), (k.choose h : ℝ) * coeff h j) = if j=k then 1 else 0 := by
  by_cases e : j=k
  · subst j
    rw [sum_eq_single k]
    · simp [coeff]
    · intro h hh hne
      have t := mem_range.mp hh
      simp [coeff,Nat.choose_eq_zero_of_lt (by omega : h<k)]
    · simp
  rw [if_neg e]
  let d := k-j
  conv_lhs => arg 1; rw [show k+1 = j+(d+1) by omega]
  rw [sum_range_add]
  have z : (∑ h ∈ range j, (k.choose h : ℝ) * coeff h j) = 0 :=
    sum_eq_zero fun h hh => by simp [coeff,Nat.choose_eq_zero_of_lt (mem_range.mp hh)]
  rw [z, zero_add]
  have ht := alt_choose d
  rw [if_neg (by omega : d ≠ 0)] at ht
  calc
    _ = (k.choose j:ℝ) * ∑ a ∈ range (d+1), (-1:ℝ)^a * d.choose a := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro a ha
      have h := mem_range.mp ha
      have f := Nat.choose_mul (by omega : j+a≤k) (Nat.le_add_right j a)
      rw [show j+a-j=a by omega] at f
      have e' : (k.choose (j+a):ℝ) * (j+a).choose j = k.choose j * (d.choose a:ℝ) := by
        exact_mod_cast f
      rw [coeff, show j+a-j=a by omega]
      calc
        _ = (-1:ℝ)^a * ((k.choose (j+a):ℝ) * (j+a).choose j) := by ring
        _ = _ := by rw [e'];ring
    _ = 0 := by rw [ht,mul_zero]

theorem binomial_inversion (k : ℕ) (g : ℕ → ℝ) :
    (∑ h ∈ range (k+1), (k.choose h : ℝ) * ∑ j ∈ range (h+1), coeff h j * g j) = g k := by
  have up (h : ℕ) (hh : h ∈ range (k+1)) :
      (∑ j ∈ range (h+1), coeff h j * g j) = ∑ j ∈ range (k+1), coeff h j * g j := by
    apply sum_subset (range_mono (mem_range.mp hh))
    intro j _ hj
    rw [mem_range] at hj
    simp [coeff, Nat.choose_eq_zero_of_lt (by omega : h<j)]
  calc
    _ = ∑ h ∈ range (k+1), (k.choose h : ℝ) * ∑ j ∈ range (k+1), coeff h j * g j :=
      sum_congr rfl fun h hh => by rw [up h hh]
    _ = ∑ j ∈ range (k+1), (if j=k then (1:ℝ) else 0)*g j := by
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j hj
      rw [←sum_mul, invert_entry _ _ (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := by simp [ite_mul]

variable {I : Type} [Fintype I]

/-- Abstract law of a prefix of a random path in a graded lattice.
    P x h y is the probability of y at level h conditional on terminal state x. -/
structure Prefix (I : Type) [Fintype I] where
  rank : I → ℕ
  P : I → ℕ → I → ℝ
  nn : ∀ x h y, 0 ≤ P x h y
  mass : ∀ x h, h ≤ rank x → ∑ y, P x h y = 1
  level : ∀ x h y, P x h y ≠ 0 → rank y = h
  ends : ∀ x, P x (rank x) x = 1
  tower : ∀ x h j z, j ≤ h → h ≤ rank x → (∑ y, P x h y * P y j z) = P x j z

namespace Prefix
variable (D : Prefix I)

def avg (x : I) (h : ℕ) (F : I → ℝ) := ∑ y, D.P x h y * F y

def c (F : I → ℝ) (x : I) := ∑ j ∈ range (D.rank x+1), coeff (D.rank x) j * D.avg x j F

lemma last (x : I) (F : I → ℝ) : D.avg x (D.rank x) F = F x := by
  classical
  unfold avg
  rw [sum_eq_single x]
  · rw [D.ends,one_mul]
  · intro y _ hy
    have l := sum_le_sum_of_subset_of_nonneg
      (f := fun i => D.P x (D.rank x) i) (subset_univ ({x,y} : Finset I))
      (fun i _ _ => D.nn _ _ i)
    rw [sum_pair (Ne.symm hy),D.ends,D.mass _ _ le_rfl] at l
    have z : D.P x (D.rank x) y = 0 := by linarith [D.nn x (D.rank x) y]
    rw [z,zero_mul]
  · simp

lemma compose (x : I) (F : I → ℝ) {j h : ℕ} (hj : j≤h) (hh : h≤D.rank x) :
    D.avg x h (fun y => D.avg y j F) = D.avg x j F := by
  unfold avg
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  rw [← sum_mul, D.tower _ _ _ _ hj hh]

theorem scalar_filter (x : I) (F : I → ℝ) :
    (∑ h ∈ range (D.rank x + 1), ((D.rank x).choose h:ℝ) * D.avg x h (D.c F)) = F x := by
  have lift (h : ℕ) (hh : h ≤ D.rank x) :
      D.avg x h (D.c F) = ∑ j ∈ range (h+1), coeff h j * D.avg x j F := by
    calc
      _ = ∑ y, D.P x h y * ∑ j ∈ range (h+1), coeff h j * D.avg y j F := by
        refine sum_congr rfl ?_
        intro y _
        by_cases h0 : D.P x h y = 0
        · simp [h0]
        · rw [c, D.level x h y h0]
      _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro j hj
        rw [← D.compose x F (Nat.le_of_lt_succ (mem_range.mp hj)) hh, avg, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ h ∈ range (D.rank x + 1), ((D.rank x).choose h:ℝ) *
          ∑ j ∈ range (h+1), coeff h j * D.avg x j F := by
      exact sum_congr rfl fun h hh => by rw [lift h (Nat.le_of_lt_succ (mem_range.mp hh))]
    _ = _ := (binomial_inversion _ (fun j => D.avg x j F)).trans (D.last _ _)

lemma c_bound (x : I) (F : I → ℝ) (limit : ∀ y, |F y| ≤ 1) :
    |D.c F x| ≤ 2^D.rank x := by
  rw [← choose_total]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have avg_bound : |D.avg x j F| ≤ 1 := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← D.mass x j hj']
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro y _
    rw [abs_mul,abs_of_nonneg (D.nn x j y)]
    exact mul_le_of_le_one_right (D.nn x j y) (limit _)
  rw [abs_mul, coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (D.rank x).choose j)]
  exact mul_le_of_le_one_right (by positivity) avg_bound

theorem translation_factor (x : I) (F : I → ℝ) (limit : ∀ y, |F y| ≤ 1)
    {a k : ℕ} (ha : a ≤ D.rank x) (hk : D.rank x ≤ k) :
    |D.c F x * (D.rank x).choose a * k.choose (D.rank x)| ≤ 8^k := by
  have h2 : (2:ℝ)^D.rank x ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  rw [abs_mul,abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (D.rank x).choose a),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ k.choose (D.rank x))]
  calc
    _ ≤ (2:ℝ)^k * 2^k * 2^k := by
      exact mul_le_mul (mul_le_mul ((D.c_bound x F limit).trans h2)
        ((choose_bound ha).trans h2) (by positivity) (by positivity))
        (choose_bound hk) (by positivity) (by positivity)
    _ = 8^k := by rw [← mul_pow, ← mul_pow]; norm_num

end Prefix
end PriorCheck

