import Gap
import BlockCross
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

/-- Signed displacement form and the ordered-pair form are identical. -/
lemma rawCount (sub : S ⊆ D) (h : ℤ) (z : ℝ) :
    raw S h z = ∑ t ∈ H D, N S h t * kernel z h t := by
  have maps : ∀ p ∈ (P S h) ×ˢ (P S h), gap p ∈ H D := by
    intro p a
    obtain ⟨x,y⟩ := mem_product.mp a
    exact mem_image_of_mem gap (mem_product.mpr ⟨sub (memP.mp x).1, sub (memP.mp y).1⟩)
  unfold raw
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ _p ∈ ((P S h) ×ˢ (P S h)).filter (fun p => gap p = t), kernel z h t := by
      apply sum_congr rfl
      exact fun p hp => by rw [(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const,fiber,nsmul_eq_mul]; rfl

theorem risk_eq (sub : S ⊆ D) (z : ℝ) : L D S z = risk D S (corr z) := by
  apply sum_congr rfl
  intro h _
  rw [rawCount sub]
  unfold kernel lead cross
  simp only [mul_add,sum_add_distrib,add_div]
  ring

/-- Subtract the universal endpoint loss from the quadratic coefficient. -/
theorem quad_strict (c : Complete D S) : quad D S ≤ 2 * (W D S - V D S) := by
  unfold W V quad
  rw [←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro h hh
  have p := c.2 h hh
  have a : N S h 2 + 1 ≤ m S h := mstrict (S:=P S h) (t:=2) (by decide) p
  calc
    _ ≤ m D h * (2*(m S h - 1)) / m S h^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (mnn ..)
      linarith
    _ = _ := by field_simp; ring

theorem refined (ca : Complete D A) (cb : Complete D B) (hom : Homo A B)
    (dp : 1 ≤ size D) (hz : |z| ≤ 1/2) :
    let d := size D
    0 < W D B - max (-z) 0 * (d-1) ∧
    risk D A (corr z) / risk D B (corr z) - 1 ≤
      (|z| * (d-1) + 2*z^2*(W D B - V D B)) /
        (W D B - max (-z) 0 * (d-1)) := by
  intro d
  have p : 0 < size D := by linarith
  have cap : size B ≤ size D := Nat.cast_le.mpr (card_le_card cb.1)
  have w : size D ≤ W D B := by
    have e := capRatio cb p cap
    rw [div_self p.ne',one_pow,mul_one] at e
    exact e
  have s : max (-z) 0 ≤ 1/2 := max_le (by linarith [neg_le_abs z]) (by norm_num)
  have pos : 0 < W D B - max (-z) 0 * (d-1) := by
    unfold d
    linarith [mul_le_mul_of_nonneg_right s (sub_nonneg.mpr dp)]
  have l := lower cb dp z
  have bp := lt_of_lt_of_le pos l
  have e : L D A z - L D B z ≤ |z| * (d-1) + 2*z^2*(W D B - V D B) := by
    rw [poly,poly,base_eq hom]
    obtain ⟨u,v⟩ := linear_bounds ca dp
    obtain ⟨a,b⟩ := linear_bounds cb dp
    have up := quad_strict ca
    rw [sameW D hom,sameV D hom] at up
    unfold d
    linarith only [lin_diff (z:=z) u a v b, mul_le_mul_of_nonneg_left up (sq_nonneg z),
      mul_nonneg (sq_nonneg z) (quad_bounds cb).1]
  have nn : 0 ≤ W D B - V D B := by linarith [(quad_bounds cb).1,quad_strict cb]
  have dd : 0 ≤ d - 1 := sub_nonneg.mpr dp
  have top : 0 ≤ |z| * (d-1) + 2*z^2*(W D B - V D B) := by positivity
  refine ⟨pos,?_⟩
  rw [← risk_eq ca.1,←risk_eq cb.1,div_sub_one bp.ne',div_le_div_iff₀ bp pos]
  exact le_trans (mul_le_mul_of_nonneg_right e pos.le) (mul_le_mul_of_nonneg_left l top)
#print axioms risk_eq
#print axioms refined
end Ruler

