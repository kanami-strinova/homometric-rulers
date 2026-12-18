import Optimal
import Mathlib.Data.Real.Archimedean
namespace ThreeLag
lemma exists_root {w : ℝ} (lo : 1/4 ≤ w) (up : w ≤ 3) :
    ∃ s : ℝ, 0 < s ∧ s^2 = w := by
  let S : Set ℝ := {x | 0 ≤ x ∧ x^2 ≤ w}
  have half : (1/2 : ℝ) ∈ S := ⟨by norm_num, by linarith⟩
  have ub : (2 : ℝ) ∈ upperBounds S := by
    intro y hy
    nlinarith [show y^2 ≤ w from hy.2]
  obtain ⟨s,hs⟩ := Real.exists_isLUB ⟨1/2,half⟩ ⟨2,ub⟩
  have l := hs.1 half
  have u := hs.2 ub
  refine ⟨s,by linarith,?_⟩
  rcases lt_trichotomy (s^2) w with h|h|h
  · let d := (w-s^2)/8
    have dp : 0 < d := by unfold d; linarith
    have du : d ≤ 1 := by unfold d; nlinarith
    have de : w = s^2+8*d := by unfold d; ring
    have m : s+d ∈ S := by
      refine ⟨by linarith, ?_⟩
      linarith [mul_nonneg dp.le (show 0 ≤ 8-2*s-d by linarith)]
    linarith [hs.1 m]
  · exact h
  · let d := (s^2-w)/8
    have dp : 0 < d := by unfold d; linarith
    have de : w = s^2-8*d := by unfold d; ring
    have m : s-d ∈ upperBounds S := by
      intro y hy
      by_contra! gt
      have yu := hs.1 hy
      have pos : 0 ≤ s+y := by linarith [show 0 ≤ y from hy.1]
      linarith [mul_nonneg pos (sub_nonneg.mpr gt.le),
        mul_nonneg dp.le (show 0 ≤ 6-s-y by linarith), show y^2 ≤ w from hy.2]
    linarith [hs.2 m]

theorem sharp_constant :
    ∃ c : ℝ, 0 < c ∧ c^2 = 3 ∧ 0 < 7-4*c ∧
      (∀ (A B : Finset ℕ) (D : ℕ), Normal A D → Normal B D → Homo A B D →
        ¬Congruent A B D → Separates A B D (7-4*c) ∧ Separates B A D (7-4*c)) ∧
      (∀ (h : ℕ) (a b g : ℝ), 13 ≤ 2*h → h < 13 →
        (∀ x, OnRuler Nine.B x → g * energy 13 x ≤ form 13 h a b x) →
        (∃ y, OnRuler Nine.A y ∧ 0 < energy 13 y ∧ form 13 h a b y ≤ -g * energy 13 y) →
        g ≤ 7-4*c) := by
  obtain ⟨c,cp,cs⟩ := exists_root (w:=3) (by norm_num) (by norm_num)
  obtain ⟨v,vp,vs⟩ := exists_root (w:=1/2) (by norm_num) (by norm_num)
  exact ⟨c,cp,cs,by nlinarith,
    fun _ _ _ => sharp_two_way cp cs vp vs, fun _ _ _ _ => Nine.upper cp cs⟩
#print axioms sharp_constant
end ThreeLag

