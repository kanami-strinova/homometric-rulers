import ShapeConvolution
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {n B b : ℕ} {A₀ L R t : ℝ}

/-- The smallness criterion is attained on a positive interval depending
    only on spectral bounds and the requested coefficient weight. -/
theorem threshold (B : ℕ) (A₀ L : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → smallScale B A₀ L t := by
  let S := A₀*2^(256*B)
  let X := 64*L*2^65*S
  let Y := 64*L*2*S*S
  let U := 1+|X|+|Y|
  let e := (1/8192:ℝ)^2
  have up : 0 < U := by unfold U;positivity
  have ep : 0 < e := by unfold e;positivity
  refine ⟨min 1 (e/U),lt_min (by norm_num) (div_pos ep up),?_⟩
  intro t lo hi
  obtain ⟨one,scale⟩ := le_min_iff.mp hi
  have core : t^2*U ≤ e :=
    (mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) up.le).trans ((le_div_iff₀ up).mp scale)
  have h₁ : X ≤ U := by unfold U;linarith [le_abs_self X,abs_nonneg Y]
  have h₂ : Y ≤ U := by unfold U;linarith [le_abs_self Y,abs_nonneg X]
  constructor
  · change 64*t^2*L*2^65*S ≤ e
    rw [show 64*t^2*L*2^65*S=t^2*X by unfold X;ring]
    exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)).trans core
  · change 64*t^2*L*2*S*S ≤ e
    rw [show 64*t^2*L*2*S*S=t^2*Y by unfold Y;ring]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)).trans core

/-- The weighted scalar norms of a valid finite-coordinate expansion are
    summable across all original degrees, with an exponential tail in n. -/
theorem correction (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (large : 2 ≤ A₀)
    (bp : 1 ≤ B) (tiny : smallScale B A₀ L t)
    (E : ℕ → Type) [∀ k, Fintype (E k)]
    (labels : ∀ k, E k → Label b k) (single : ∀ k, Function.Injective (labels k))
    (w : ∀ k, E k → ℝ) (nn : ∀ k i, 0 ≤ w k i)
    (pieces : ∀ k i, Piece n k B A₀ L R t (w k i)) :
    ∃ total, total ≤ R*(1/2:ℝ)^(n/32) ∧ SeriesLimit (fun k => ∑ i, w k i) total :=
  limit_of_partial _ (fun k => sum_nonneg fun i _ => nn k i) _
    (fun d => polynomial hn hr hl large bp tiny d E labels single w pieces)

/-- Positive degree contributions to the retained width-filter variance.
    Applies to every finite truncation, without requiring orthogonality
    between different degrees in this scalar calculation. -/
theorem retained (d : ℕ) (v : ℕ → ℝ) (q : ℝ) (nn : 0 ≤ q) (small : q ≤ 1/2)
    (bd : ∀ j, 0 < j → v j ≤ R^2*q^j) :
    (∑ i ∈ range d, v (i+1)) ≤ R^2 := by
  calc
    _ ≤ ∑ i ∈ range d, R^2*(1/2:ℝ)^(0+1+i) := by
      apply sum_le_sum
      intro i _
      rw [show 0+1+i=i+1 by omega]
      exact (bd _ (by omega)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ nn small _) (sq_nonneg R))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_of_le_one_right (sq_nonneg R)
      have e := geometric 0 d
      rw [pow_zero] at e
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (1/2:ℝ)^(0+d))).trans_eq e

#print axioms threshold
#print axioms correction
#print axioms retained
end PriorCheck.Shape
