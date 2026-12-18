import First
import Mathlib.Data.Real.Archimedean
namespace LinearCode.Law

namespace ScaleRoots

lemma powerLip (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    y^n-x^n ≤ n*(y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ hx (h.trans hy) (n:=n)) (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (pow_le_pow_left₀ hx h n))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith

theorem root_unit {a : ℝ} {n : ℕ} (ha : 0 < a) (ha' : a ≤ 1) (hn : 0 < n) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ x^n = a := by
  let S : Set ℝ := {y | 0 ≤ y ∧ y ≤ 1 ∧ y^n ≤ a}
  let r := sSup S
  have h0 : (0:ℝ) ∈ S := ⟨le_rfl,zero_le_one,by simpa [zero_pow hn.ne'] using ha.le⟩
  have he : S.Nonempty := ⟨0,h0⟩
  have hb : BddAbove S := ⟨1,fun _ h => h.2.1⟩
  have hr : 0 ≤ r := le_csSup hb h0
  have hr' : r ≤ 1 := csSup_le he fun _ h => h.2.1
  have hp : 0 < (n:ℝ) := by positivity
  have eq : r^n = a := by
    rcases lt_trichotomy (r^n) a with hl|hle|hg
    · have hu : r < 1 := lt_of_le_of_ne hr' (fun e => by rw [e,one_pow] at hl; linarith)
      let d := min (1-r) ((a-r^n)/(n:ℝ))
      have hd : 0 < d := lt_min (by linarith) (div_pos (by linarith) hp)
      have hd' : r+d ≤ 1 := by linarith [show d ≤ 1-r from min_le_left _ _]
      have hm : r+d ∈ S := by
        refine ⟨by positivity,hd',?_⟩
        have h₁ : d * n ≤ a-r^n := (le_div_iff₀ hp).mp (min_le_right _ _)
        linarith [powerLip n hr (by linarith : r ≤ r+d) hd']
      have := show r+d ≤ r from le_csSup hb hm
      linarith
    · exact hle
    · let d := (r^n-a)/(n:ℝ)
      have hd : 0 < d := div_pos (by linarith) hp
      obtain ⟨x,hx,hxr⟩ := exists_lt_of_lt_csSup he (show r-d < r by linarith)
      have e := powerLip n hx.1 (show x ≤ r from le_csSup hb hx) hr'
      have h₁ : (r-x) * n < r^n-a :=
        (lt_div_iff₀ hp).mp (show r-x < d by linarith)
      linarith [hx.2.2]
  refine ⟨r,lt_of_le_of_ne hr ?_,hr',eq⟩
  intro e
  rw [←e,zero_pow hn.ne'] at eq
  linarith


end ScaleRoots

/-- On the rank family the bias gap between the zero column and a
    nonzero column is within a factor two of q/d. -/
lemma gap_bounds (d q : ℝ) (hq : 4 ≤ q) (hd : 16*q ≤ d) :
    q/(2*d) ≤ (d*(q-2)+1)/(d-1)^2 ∧ (d*(q-2)+1)/(d-1)^2 ≤ 2*q/d := by
  have dp : 0 < d := by linarith
  have qp : 0 < q := by linarith
  have der : 0 < (d-1)^2 := pow_pos (by linarith) _
  have small : (d-1)^2 ≤ d^2 := by linarith
  have big : d^2 ≤ 2 * (d-1)^2 := by nlinarith [sq_nonneg (d-2)]
  have lo : d*q ≤ 2 * (d*(q-2)+1) := by nlinarith
  have hi : d*(q-2)+1 ≤ d*q := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) der]
    linarith only [mul_le_mul_of_nonneg_left small qp.le,
      mul_le_mul_of_nonneg_right lo dp.le]
  · rw [div_le_div_iff₀ der dp]
    linarith only [mul_le_mul_of_nonneg_left big qp.le,
      mul_le_mul_of_nonneg_right hi dp.le]

theorem choose_scale (d q : ℝ) (hq : 4 ≤ q) (hd : 16*q ≤ d) :
    ∃ t : ℝ, 0 < t ∧ t^2*q = d-2 ∧
      (let b := t * ((d*(q-2)+1)/(d-1)^2)
       0 < b ∧ b ≤ 1/2 ∧ q/64 ≤ d*b^2/8) := by
  have qp : 0 < q := by linarith
  have dp : 0 < d := by linarith
  have sp : 0 < d-2 := by linarith
  obtain ⟨x,hx,_,ex⟩ := ScaleRoots.root_unit (a := q/(d-2)) (n := 2)
    (div_pos qp sp) (by rw [div_le_iff₀ sp];linarith) (by decide)
  let t := 1/x
  have tp : 0 < t := by unfold t; positivity
  have sqt : t^2 = (d-2)/q := by
    rw [show t = 1/x from rfl,div_pow,ex,one_pow]
    field_simp
  refine ⟨t,tp,by rw [sqt,div_mul_cancel₀ _ qp.ne'],?_⟩
  let g := (d*(q-2)+1)/(d-1)^2
  obtain ⟨lo,hi⟩ := gap_bounds d q hq hd
  have gp : 0 < g := lt_of_lt_of_le (by positivity) lo
  have upper : (t*g)^2 ≤ 4*q/d := by
    rw [mul_pow,sqt]
    calc
      _ ≤ (d/q)*(2*q/d)^2 :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) qp.le)
          (pow_le_pow_left₀ gp.le hi 2) (sq_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have lower : q/(8*d) ≤ (t*g)^2 := by
    rw [mul_pow,sqt]
    calc
      _ = ((d/2)/q)*(q/(2*d))^2 := by field_simp; ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (by linarith) qp.le)
          (pow_le_pow_left₀ (by positivity) lo 2) (sq_nonneg _) (by positivity)
  refine ⟨mul_pos tp gp,?_,?_⟩
  · have small : 4*q/d ≤ 1/4 := by rw [div_le_iff₀ dp];linarith
    change t*g ≤ 1/2
    nlinarith
  · rw [div_le_iff₀ (by positivity)] at lower
    change q/64 ≤ d*(t*g)^2/8
    linarith

end LinearCode.Law
#print axioms LinearCode.Law.choose_scale
