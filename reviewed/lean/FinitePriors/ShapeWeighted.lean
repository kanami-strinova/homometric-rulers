import ShapeTensor
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {n k j l : ℕ} {f R t L S C U g : ℝ}

lemma factorial_pair (eq : j+l=k) :
    (j.factorial:ℝ)*l.factorial ≤ k.factorial := by
  have one := Nat.choose_pos (show j ≤ k by omega)
  have e := Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega)
  rw [show k-j=l by omega, mul_assoc] at e
  exact_mod_cast (Nat.le_mul_of_pos_left (j.factorial*l.factorial) one).trans_eq e

/-- Row filter after squaring. The factors n^j and k! are cleared so the
    inequality is valid even when j or l is zero. -/
theorem row_weight (eq : j+l=k) (hc : 0 ≤ C) (hl : 1 ≤ L) (hs : 0 ≤ S)
    (hu : 0 ≤ U) (hf : 0 ≤ f)
    (coeff : k.factorial*U ≤ R^2 * (t^2)^k * (n:ℝ)^k)
    (mult : (n:ℝ)^l*f ≤ l.factorial * C^k) :
    j.factorial * L^j * (64^k * (U * (f * S^k))) ≤
      (n:ℝ)^j * R^2 * (64 * t^2 * L * C * S)^k := by
  have pos : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = j.factorial * L^j * (64^k * ((k.factorial*U) * (f * S^k))) := by ring
    _ ≤ j.factorial * L^k * (64^k * ((R^2 * (t^2)^k * (n:ℝ)^k) * (f * S^k))) := by
      have nn : 0 ≤ L := by linarith
      gcongr <;> first | assumption | omega
    _ = ((n:ℝ)^j * R^2 * (64 * t^2 * L * S)^k) * (j.factorial * ((n:ℝ)^l * f)) := by
      simp only [mul_pow]
      rw [←eq,pow_add]
      ring
    _ ≤ ((n:ℝ)^j * R^2 * (64 * t^2 * L * S)^k) * (k.factorial * C^k) := by
      have nn : 0 ≤ L := by linarith
      have cp : 0 ≤ C^k := pow_nonneg hc _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (mul_le_mul_of_nonneg_left mult (by positivity : 0 ≤ (j.factorial:ℝ)))
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (factorial_pair eq) cp
    _ = _ := by simp only [mul_pow];ring

theorem width_weight (jk : j ≤ k) (hl : 1 ≤ L) (hs : 0 ≤ S)
    (hf : 0 ≤ f)
    (coeff : U ≤ R^2 * (t^2)^k * g)
    (hook : j.factorial*g*f ≤ S^k * (2*(n:ℝ))^j) :
    j.factorial * L^j * (64^k * (U * (f * S^k))) ≤
      (n:ℝ)^j * R^2 * (64 * t^2 * L * 2 * S * S)^k := by
  have nn : 0 ≤ L := by linarith
  calc
    _ ≤ j.factorial * L^j * (64^k * ((R^2 * (t^2)^k * g) * (f * S^k))) := by gcongr
    _ = (L^j * 64^k * R^2 * (t^2)^k * S^k) * (j.factorial*g*f) := by ring
    _ ≤ (L^j * 64^k * R^2 * (t^2)^k * S^k) * (S^k * (2*(n:ℝ))^j) :=
      mul_le_mul_of_nonneg_left hook (by positivity)
    _ ≤ (L^k * 64^k * R^2 * (t^2)^k * S^k) * (S^k * (2^k*(n:ℝ)^j)) := by
      rw [mul_pow];gcongr <;> first | assumption | norm_num
    _ = _ := by simp only [mul_pow];ring

#print axioms row_weight
#print axioms width_weight
end PriorCheck.Shape
