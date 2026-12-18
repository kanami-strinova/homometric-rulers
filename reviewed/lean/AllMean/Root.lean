import Decoding
import Mathlib.Data.Real.Archimedean
namespace AllMean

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

theorem parameters {b n : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    ∃ q h : ℝ, 0 < q ∧ q < 1 ∧ (b:ℝ)*q^n=1 ∧ 0<h ∧ q*h^2=1-q := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp' : 0 < (b:ℝ) := by linarith
  obtain ⟨q,hq,hq1,he⟩ := root_unit (a:=1/(b:ℝ)) (by positivity)
    (by rw [div_le_iff₀ hp']; linarith) hn
  have hq' : q < 1 := by
    apply lt_of_le_of_ne hq1
    intro e
    rw [e,one_pow,eq_div_iff hp'.ne'] at he
    linarith
  obtain ⟨x,hx,_,he'⟩ := root_unit (a:=q*(1-q)) (n:=2)
    (mul_pos hq (by linarith)) (by nlinarith) (by decide)
  refine ⟨q,x/q,hq,hq',?_,by positivity,?_⟩
  · rw [he]; field_simp
  · rw [div_pow,he']; field_simp; ring
end AllMean

