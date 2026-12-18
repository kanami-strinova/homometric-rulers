import Energy
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

variable {r : ℤ → ℝ}

lemma sameV (D : Marks) (e : Homo A B) : V D A = V D B := by
  unfold V
  exact sum_congr rfl fun h _ => by rw [e h]

lemma sameErr (D : Marks) (r : ℤ → ℝ) (e : Homo A B) :
    err D A r = err D B r := by
  unfold err
  exact sum_congr rfl fun h _ => by rw [e h]

lemma Wpos (c : Complete D S) (p : 0 < size D) : 0 < W D S := by
  by_contra! w
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg w (sq_nonneg _)))
    (lt_of_lt_of_le (pow_pos p 3) (coverage c p))

lemma spos (c : Complete D S) (p : 0 < size D) : 0 < size S := by
  simpa using c.2 0 (zeroH p)

/-- Finite-dimensional inequality. No assumption about the sign of the correlations. -/
theorem riskGap (ca : Complete D A) (cb : Complete D B) (hom : Homo A B)
    (p : 0 < size D) (unit : r 0 = 1) {e : ℝ} (es : e < 1)
    (exception : err D B r ≤ W D B * e) :
    0 < risk D B r ∧
    risk D A r / risk D B r ≤
      (energy D r - (energy D r - 1)*(size D / size B ^ 2) + e) / (1-e) := by
  have u := (weighted ca p unit).2
  have l := (weighted cb p unit).1
  rw [sameW D hom,sameV D hom,sameErr D r hom] at u
  have pen : W D B * (size D/size B^2) ≤ V D B := by
    rw [←mul_div_assoc,div_le_iff₀ (pow_pos (spos cb p) 2)]
    exact penalty cb p
  have pr : size D/size B^2 ≤ 1 := by
    have cnt : size D ≤ size B ^ 2 := by
      calc
        size D = (∑ h ∈ H D, m D h)/size D := by rw [total (Subset.refl D)]; field_simp; ring
        _ ≤ ∑ h ∈ H D, m B h := by
          rw [div_eq_mul_inv,sum_mul]
          apply sum_le_sum
          intro h hh
          rw [← div_eq_mul_inv]
          have a : 0 < (P B h).card := Nat.cast_pos.mp (cb.2 h hh)
          have b : (1:ℝ) ≤ m B h := by unfold m; exact_mod_cast (show 1 ≤ _ from a)
          exact le_trans ((div_le_one p).mpr (mle D h)) b
        _ = _ := total cb.1
    exact (div_le_one (pow_pos (spos cb p) 2)).mpr cnt
  have n : 0 ≤ err D B r := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (div_nonneg (mnn ..) (mnn ..)) (sum_nonneg fun _ _ => abs_nonneg _)
  have en := sub_nonneg.mpr (eone p unit)
  have wp := Wpos cb p
  have ep : 0 ≤ e := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg wp h]
  let top := energy D r - (energy D r - 1)*(size D/size B^2) + e
  have tn : 0 ≤ top := by
    unfold top
    linarith [mul_le_mul_of_nonneg_left pr en]
  have a1 : risk D A r ≤ W D B * top := by
    unfold top
    linarith [mul_le_mul_of_nonneg_left pen en]
  have a2 : W D B * (1-e) ≤ risk D B r := by linarith
  have d := sub_pos.mpr es
  have bp := lt_of_lt_of_le (mul_pos wp d) a2
  refine ⟨bp, (div_le_div_iff₀ bp d).mpr ?_⟩
  change risk D A r * (1-e) ≤ top * risk D B r
  linarith only [mul_le_mul_of_nonneg_right a1 d.le, mul_le_mul_of_nonneg_left a2 tn]

/-- Separate a fixed finite set of small lags from all remaining lags.
    The constant on the latter lags can be arbitrarily small in the l² case. -/
theorem splitErr (c : Complete D S) (p : 0 < size D) {F : Marks} {b e : ℝ}
    (bn : 0 ≤ b) (en : 0 ≤ e)
    (short : ∀ h ∈ H D, h ∈ F → overlap D r h ≤ b)
    (long : ∀ h ∈ H D, h ∉ F → overlap D r h ≤ e) :
    err D S r ≤ W D S * (e + size F*b*(size S/size D)^2) := by
  let x := fun h => m D h / m S h
  have bound : err D S r ≤ W D S * e + size F*(size D * b) := by
    calc
      _ ≤ ∑ h ∈ H D, (x h*e + if h ∈ F then size D*b else 0) := by
        apply sum_le_sum
        intro h hh
        have xn : 0 ≤ x h := div_nonneg (mnn ..) (mnn ..)
        change x h * overlap D r h ≤ _
        by_cases a : h ∈ F
        · rw [if_pos a]
          have t : 0 < (P S h).card := Nat.cast_pos.mp (c.2 h hh)
          have s : (1:ℝ) ≤ m S h := by unfold m; exact_mod_cast (show 1 ≤ _ from t)
          have u : x h ≤ size D :=
            le_trans (div_le_self (mnn ..) s) (mle ..)
          exact le_add_of_nonneg_of_le (mul_nonneg xn en)
            (le_trans (mul_le_mul_of_nonneg_left (short h hh a) xn)
              (mul_le_mul_of_nonneg_right u bn))
        rw [if_neg a,add_zero]
        exact mul_le_mul_of_nonneg_left (long h hh a) xn
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_mul,←sum_filter,sum_const,nsmul_eq_mul]
        have sub : (H D).filter (fun h => h ∈ F) ⊆ F := fun _ a => (mem_filter.mp a).2
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card sub)) (mul_nonneg p.le bn))
  have eq := capRatio c p (le_refl _)
  have nn : 0 ≤ size F := Nat.cast_nonneg _
  linarith only [bound,mul_le_mul_of_nonneg_left eq (mul_nonneg nn bn)]
#print axioms riskGap
#print axioms splitErr
end Ruler

