import Upper
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

variable {r : ℤ → ℝ}
def energy (D : Marks) (r : ℤ → ℝ) := ∑ t ∈ H D, (r t)^2
def overlap (D : Marks) (r : ℤ → ℝ) (h : ℤ) :=
  ∑ t ∈ H D, |r (t+h) * r (t-h)|
def lead (D S : Marks) (r : ℤ → ℝ) (h : ℤ) :=
  (∑ t ∈ H D, N S h t * (r t)^2) / m S h ^ 2
def cross (D S : Marks) (r : ℤ → ℝ) (h : ℤ) :=
  (∑ t ∈ H D, N S h t * (r (t+h) * r (t-h))) / m S h ^ 2
def risk (D S : Marks) (r : ℤ → ℝ) :=
  ∑ h ∈ H D, m D h * (lead D S r h + cross D S r h)
def V (D S : Marks) := ∑ h ∈ H D, m D h / m S h ^ 2
def err (D S : Marks) (r : ℤ → ℝ) :=
  ∑ h ∈ H D, (m D h / m S h) * overlap D r h

lemma zeroH (p : 0 < size D) : (0:ℤ) ∈ H D := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp p : 0 < D.card)
  exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,sub_self x⟩

lemma eone (p : 0 < size D) (unit : r 0 = 1) : 1 ≤ energy D r := by
  have u := single_le_sum (s:=H D) (f:=fun i => (r i)^2)
     (fun i _ => sq_nonneg _) (zeroH p)
  simpa [unit,energy] using u

lemma lead_bounds (c : Complete D S) (p : 0 < size D) (unit : r 0 = 1) (hh : h ∈ H D) :
    1 / m S h ≤ lead D S r h ∧
    lead D S r h ≤ energy D r / m S h - (energy D r-1)/m S h^2 := by
  have hp := c.2 h hh
  have m0 : N S h 0 = m S h := mzero
  have lo := single_le_sum (s:=H D) (f:=fun t => N S h t * (r t)^2)
    (fun t _ => mul_nonneg (Nnn ..) (sq_nonneg _)) (zeroH p)
  simp only [m0,unit,one_pow,mul_one] at lo
  have up : (∑ t ∈ H D, N S h t * (r t)^2) ≤
      (m S h - 1) * energy D r + 1 := by
    calc
      _ ≤ ∑ t ∈ H D, ((m S h - 1)*(r t)^2 + if t=0 then (1:ℝ) else 0) := by
        apply sum_le_sum
        intro t _
        by_cases et : t=0
        · rw [et,m0,unit,if_pos rfl]; linarith
        rw [if_neg et,add_zero]
        have v : N S h t + 1 ≤ m S h := mstrict (S:=P S h) et hp
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (zeroH p)]
        rfl
  unfold lead
  constructor
  · rw [div_le_div_iff₀ hp (pow_pos hp 2)]
    nlinarith [mul_le_mul_of_nonneg_right lo hp.le]
  calc
    _ ≤ ((m S h - 1) * energy D r + 1)/m S h^2 :=
      div_le_div_of_nonneg_right up (sq_nonneg _)
    _ = _ := by field_simp; ring

lemma cross_bound (c : Complete D S) (r : ℤ → ℝ) (hh : h ∈ H D) :
    |cross D S r h| ≤ overlap D r h / m S h := by
  have hp := c.2 h hh
  unfold cross
  rw [abs_div,abs_of_nonneg (sq_nonneg (m S h))]
  have u : |∑ t ∈ H D, N S h t * (r (t+h) * r (t-h))| ≤ m S h * overlap D r h := by
    unfold overlap
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs ..) (sum_le_sum ?_)
    intro t _
    rw [abs_mul,abs_of_nonneg (Nnn S h t)]
    exact mul_le_mul_of_nonneg_right (Nle ..) (abs_nonneg _)
  calc
    _ ≤ m S h * overlap D r h / m S h^2 := div_le_div_of_nonneg_right u (sq_nonneg _)
    _ = _ := by field_simp; ring

lemma weighted (c : Complete D S) (p : 0 < size D) (unit : r 0 = 1) :
    W D S - err D S r ≤ risk D S r ∧
    risk D S r ≤ energy D r * W D S - (energy D r-1)*V D S + err D S r := by
  unfold W err risk V
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro h hh
    have l := add_le_add (lead_bounds c p unit hh).1 (abs_le.mp (cross_bound c r hh)).1
    have e := mul_le_mul_of_nonneg_left l (mnn D h)
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e]
  · apply sum_le_sum
    intro h hh
    have l := add_le_add (lead_bounds c p unit hh).2 (abs_le.mp (cross_bound c r hh)).2
    have e := mul_le_mul_of_nonneg_left l (mnn D h)
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e]

theorem penalty (c : Complete D S) (p : 0 < size D) :
    W D S * size D ≤ V D S * size S ^ 2 := by
  have q := sum_sq_le_sum_mul_sum_of_sq_eq_mul (H D) (r:=fun h => m D h / m S h)
    (f:=fun h => m D h / m S h ^ 2) (g:=m D)
    (fun _ _ => div_nonneg (mnn ..) (sq_nonneg _)) (fun _ _ => mnn ..)
    (fun i _ => by rw [div_pow]; ring)
  rw [total (Subset.refl D)] at q
  change W D S ^ 2 ≤ V D S * size D ^ 2 at q
  have r := mul_le_mul_of_nonneg_left (coverage c p) (Wnn D S)
  have t := mul_le_mul_of_nonneg_right q (sq_nonneg (size S))
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  linarith only [r,t]
#print axioms weighted
#print axioms penalty
end Ruler

