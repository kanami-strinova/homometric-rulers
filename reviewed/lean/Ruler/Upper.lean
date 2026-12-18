import Coefficients
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

lemma lin_diff {a b u z : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a1 : a ≤ u) (b1 : b ≤ u) :
    z*a-z*b ≤ |z| * u := by
  rcases le_total 0 z with p|p
  · rw [abs_of_nonneg p]
    nlinarith
  rw [abs_of_nonpos p]
  nlinarith

lemma sameW (D : Marks) (e : Homo A B) : W D A = W D B := by
  unfold W
  exact sum_congr rfl fun h _ => by rw [e h]

lemma lower (c : Complete D S) (dp : 1 ≤ size D) (z : ℝ) :
    W D S - max (-z) 0 * (size D - 1) ≤ L D S z := by
  obtain ⟨u,v⟩ := linear_bounds c dp
  have t := fixed_ge c z
  have q := mul_nonneg (sq_nonneg z) (quad_bounds c).1
  rw [poly]
  have l := mul_le_mul_of_nonneg_right (le_max_left (-z) 0) u
  have r := mul_le_mul_of_nonneg_left v (le_max_right (-z) 0)
  linarith

lemma delta (ca : Complete D A) (cb : Complete D B) (dp : 1 ≤ size D)
    (hom : Homo A B) (z : ℝ) :
    L D A z - L D B z ≤ |z| * (size D - 1) + 2*z^2*W D B := by
  rw [poly,poly,base_eq hom]
  obtain ⟨u,v⟩ := linear_bounds ca dp
  obtain ⟨s,t⟩ := linear_bounds cb dp
  have l := lin_diff (z:=z) u s v t
  have x := (quad_bounds ca).2
  rw [sameW D hom] at x
  have a := mul_le_mul_of_nonneg_left x (sq_nonneg z)
  have b := mul_nonneg (sq_nonneg z) (quad_bounds cb).1
  linarith

lemma fraction {a b w d z p : ℝ} (wp : 0 < w)
    (cov : d-1 ≤ w*p) (nn : 0 ≤ p) (small : p*max (-z) 0 < 1)
    (lo : w - max (-z) 0 * (d - 1) ≤ b)
    (diff : a-b ≤ |z| * (d - 1) + 2*z^2*w) :
    0 < b ∧ a/b-1 ≤ (2*z^2+p*|z|)/(1-p*max (-z) 0) := by
  have den : 0 < 1-p*max (-z) 0 := by linarith
  have num : 0 ≤ 2*z^2+p*|z| := by positivity
  have l : w*(1-p*max (-z) 0) ≤ b := by
    linarith [mul_le_mul_of_nonneg_right cov (le_max_right (-z) 0)]
  have u : a-b ≤ w*(2*z^2+p*|z|) := by
    linarith [mul_le_mul_of_nonneg_right cov (abs_nonneg z)]
  have bp := lt_of_lt_of_le (mul_pos wp den) l
  refine ⟨bp,?_⟩
  rw [div_sub_one bp.ne', div_le_div_iff₀ bp den]
  linarith only [mul_le_mul_of_nonneg_right u den.le,mul_le_mul_of_nonneg_right l num]

/-- Sharpened bound. The loss is defined by the exact real Gaussian
    pairing kernel, not by an assumed bound on its coefficients. -/
theorem sharpened (ca : Complete D A) (cb : Complete D B) (hom : Homo A B)
    (dp : 1 ≤ size D) {K : ℝ} (budget : size B ≤ K) (cap : K ≤ size D)
    (hz : |z| ≤ 1/2) :
    let p := (K/size D)^2
    0 < L D B z ∧ L D A z / L D B z - 1 ≤ (2*z^2+p*|z|)/(1-p*max (-z) 0) := by
  intro p
  have dd : 0 < size D := by linarith
  have c := capRatio cb dd budget
  have n : 0 ≤ p := sq_nonneg _
  have k : 0 ≤ K := le_trans (Nat.cast_nonneg B.card) budget
  have r : K / size D ≤ 1 := (div_le_one dd).mpr cap
  have pr : p ≤ 1 := by
    unfold p
    nlinarith [div_nonneg k dd.le]
  have v : max (-z) 0 ≤ 1/2 := max_le (by linarith [neg_le_abs z]) (by norm_num)
  have small : p*max (-z) 0 < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left v n]
  have wp : 0 < W D B := by
    by_contra! he
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg he n)) (lt_of_lt_of_le dd c)
  exact fraction wp (le_trans (by linarith : size D - 1 ≤ size D) c) n small
    (lower cb dp z) (delta ca cb dp hom z)
#print axioms sharpened
end Ruler

