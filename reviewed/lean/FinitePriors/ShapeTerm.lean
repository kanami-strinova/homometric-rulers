import ShapeWeighted
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I J : Type} [Fintype I] [Fintype J]
variable {n k j l : ℕ} {f R t L S C g c : ℝ}
variable {A : I → J → ℝ} {x : J → ℝ}
    {P : (I → J → ℝ) → I → J → ℝ} {Q : (I → ℝ) → I → ℝ}

theorem weighted_tensor (hp : orthogonal P) (hq : finalOrthogonal Q)
    (hl : 1 ≤ L) (hc : |c| ≤ 8^k) (hx : energy x ≤ f * S^k) (j : ℕ) :
    j.factorial * L^j * energy (block c A x P Q) ≤
      j.factorial * L^j * (64^k * (massSq A * (f * S^k))) := by
  have cb : c^2 ≤ (64:ℝ)^k := by
    rw [←sq_abs,show (64:ℝ) = 8^2 by norm_num,←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hc _
  have nn : 0 ≤ L := by linarith
  refine mul_le_mul_of_nonneg_left ((tensor hp hq le_rfl hx).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right cb (mul_nonneg (massSq_nn A) ((energy_nn x).trans hx))

theorem row_block (hp : orthogonal P) (hq : finalOrthogonal Q)
    (eq : j+l=k) (hl : 1 ≤ L) (hs : 0 ≤ S) (hf : 0 ≤ f)
    (hc : |c| ≤ 8^k) (hx : energy x ≤ f * S^k)
    (coeff : k.factorial*massSq A ≤ R^2 * (t^2)^k * (n:ℝ)^k)
    (mult : (n:ℝ)^l*f ≤ l.factorial * ((2:ℝ)^65)^k) :
    j.factorial * L^j * energy (block c A x P Q) ≤
      (n:ℝ)^j * R^2 * (64 * t^2 * L * 2^65 * S)^k :=
  (weighted_tensor hp hq hl hc hx _).trans
    (row_weight eq (by positivity) hl hs (massSq_nn A) hf coeff mult)

theorem width_block (hp : orthogonal P) (hq : finalOrthogonal Q)
    (jk : j ≤ k) (hl : 1 ≤ L) (hs : 0 ≤ S) (hf : 0 ≤ f)
    (hc : |c| ≤ 8^k) (hx : energy x ≤ f * S^k)
    (coeff : massSq A ≤ R^2 * (t^2)^k * g)
    (hook : j.factorial*g*f ≤ S^k * (2*(n:ℝ))^j) :
    j.factorial * L^j * energy (block c A x P Q) ≤
      (n:ℝ)^j * R^2 * (64 * t^2 * L * 2 * S * S)^k :=
  (weighted_tensor hp hq hl hc hx _).trans (width_weight jk hl hs hf coeff hook)

#print axioms row_block
#print axioms width_block
end PriorCheck.Shape
