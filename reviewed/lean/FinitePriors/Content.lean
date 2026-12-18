import Durfee
open Finset
noncomputable section
namespace PriorCheck

/-- The hook-content product. Row/column indices are zero-based. In a genuine
    partition reaching row a the factor at box (a,0) already vanishes. -/
def content {I : Type} [Fintype I] (a : ℕ) (row col : I → ℕ) : ℝ :=
  ∏ i, ((a + col i - row i : ℕ) : ℝ)

variable {I : Type} [Fintype I]

lemma content_nn (a : ℕ) (row col : I → ℕ) :
    0 ≤ content a row col := by
  exact prod_nonneg fun _ _ => by positivity

lemma row_lower {a m : ℕ} (row col : I → ℕ) (small : ∀ i, row i < m) :
    ((a+1-m : ℕ) : ℝ)^Fintype.card I ≤ content a row col := by
  unfold content
  rw [← card_univ, ← prod_const]
  exact prod_le_prod (fun _ _ => by positivity) fun i _ => by
    exact_mod_cast (show a+1-m ≤ a+col i-row i by have := small i; omega)

lemma width_upper {n m : ℕ} (row col : I → ℕ) (small : ∀ i, col i < m) :
    content n row col ≤ ((n : ℝ) + m)^Fintype.card I := by
  unfold content
  rw [← card_univ, ← prod_const]
  exact prod_le_prod (fun _ _ => by positivity) fun i _ => by
    exact_mod_cast (show n+col i-row i ≤ n+m by have := small i; omega)

/-- Forward bound for a retained block in the variance formula, including
    the 3^2 covariance factor and both integer roundings. -/
theorem variance_factor {n N : ℕ} (hn : 0 < n) (block : n ≤ 4*N)
    (row col : I → ℕ) (small : ∀ i, row i < n/32) :
    let k := Fintype.card I
    (9:ℝ)^k * k.factorial / content (N/2) row col ≤ k.factorial * (96/(n:ℝ))^k := by
  intro k
  let a := N/2+1-n/32
  have pos : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have c : (a:ℝ)^k ≤ content (N/2) row col := row_lower row col small
  have f : (9:ℝ) * n ≤ 96 * (a:ℝ) := by
    exact_mod_cast (show 9 * n ≤ 96 * a by omega)
  have u : (9:ℝ) ≤ 96/(n:ℝ) * a := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr f
  apply (div_le_iff₀ (lt_of_lt_of_le (pow_pos pos k) c)).mpr
  calc
    _ ≤ (96/(n:ℝ)*a)^k * k.factorial :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) u _) (by positivity)
    _ = k.factorial * (96/(n:ℝ))^k * (a:ℝ)^k := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)

/-- Reverse direction, the inequality labelled eq:two after the
    representation-theoretic restriction and hook-content identities. -/
theorem restriction_factor {n m : ℕ} (row col : I → ℕ) (small : ∀ i, col i < m)
    (fmu fnu fxi smu snu sxi gxi : ℝ)
    (fn : 0 < fnu) (sm : 0 ≤ smu) (gx : 0 ≤ gxi)
    (subdim : fmu * fnu ≤ fxi) (submult : sxi ≤ smu * snu)
    (hook1 : gxi * fxi = sxi)
    (hook2 : (Fintype.card I).factorial * snu = fnu * content n row col) :
    let j := Fintype.card I
    j.factorial * gxi * fmu ≤ smu * content n row col ∧
      smu * content n row col ≤ smu * ((n:ℝ)+m)^j := by
  intro j
  refine ⟨?_, mul_le_mul_of_nonneg_left (width_upper row col small) sm⟩
  apply le_of_mul_le_mul_right _ fn
  calc
    _ = j.factorial * gxi * (fmu*fnu) := by ring
    _ ≤ j.factorial * gxi * fxi := mul_le_mul_of_nonneg_left subdim (by positivity)
    _ = j.factorial * sxi := by rw [mul_assoc,hook1]
    _ ≤ j.factorial * (smu * snu) := mul_le_mul_of_nonneg_left submult (by positivity)
    _ = smu * content n row col * fnu := by
      rw [mul_left_comm,show (j.factorial:ℝ)*snu = _ from hook2]
      ring
end PriorCheck
