import Uniform
open Finset Rectangle
noncomputable section
namespace Joint.Runs
variable {ι : Type} (U : Runs ι)

/-- Unit variance and MA(1) correlation -(1-δ)/2 at distance one. -/
def maCov (δ : ℝ) (i j : ℤ) : ℝ :=
  (if i = j then 1 else 0) - (if |i-j| = 1 then (1-δ)/2 else 0)

/-- Twice the sum of the ordered block energies. For the full ordered
    run decomposition of a symmetric weight matrix, this is the usual
    Gaussian quadratic-form variance. -/
def maVariance (P : ι → Kernel) (δ : ℝ) : ℝ :=
  2 * ∑ k ∈ U.rect, dot (U.r k) (U.s k) (P k)
    (act (U.r k) (U.s k) (maCov δ) (maCov δ) (P k))

lemma gram_mix (δ : ℝ) {n i j : ℤ} (hi : i ∈ run n) :
    (1-δ/2)*gram n edge edge i j + (δ/2)*gram n plusEdge plusEdge i j =
      2 * maCov δ i j := by
  have hp := mem_seg.mp hi
  have h1 : i ∈ run (n+1) := by simp [run]; omega
  have h2 : i+1 ∈ run (n+1) := by simp [run]; omega
  have he : |i-j| = 1 ↔ i = j+1 ∨ i+1 = j := by
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
    omega
  simp [gram, edge, plusEdge, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    h1, h2, maCov, he]
  split_ifs <;> first | ring1 | omega


/-- The innovation formula equals four times the sum of the original
    covariance energies. This algebraic identity works for all real δ
    and arbitrary rectangular block weights, without invertibility. -/
theorem variance2_eq_four (P : ι → Kernel) (δ : ℝ) :
    U.variance2 P δ = 4 * ∑ k ∈ U.rect, dot (U.r k) (U.s k) (P k)
      (act (U.r k) (U.s k) (maCov δ) (maCov δ) (P k)) := by
  unfold variance2
  rw [show U.cost P = U.grams P edge edge from rfl]
  unfold grams
  simp_rw [Joint.product]
  unfold dot act
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro y _
  have hi' := gram_mix δ (j:=j) hi
  have hx' := gram_mix δ (j:=y) hx
  rw [show maCov δ i j = ((1-δ/2)*gram (U.r k) edge edge i j +
      (δ/2)*gram (U.r k) plusEdge plusEdge i j)/2 by linarith only [hi'],
      show maCov δ x y = ((1-δ/2)*gram (U.s k) edge edge x y +
      (δ/2)*gram (U.s k) plusEdge plusEdge x y)/2 by linarith only [hx']]
  ring

theorem variance2_eq_maVariance (P : ι → Kernel) (δ : ℝ) :
    U.variance2 P δ = 2 * U.maVariance P δ := by
  rw [U.variance2_eq_four, maVariance, ← mul_assoc]
  norm_num

#print axioms gram_mix
#print axioms variance2_eq_four
#print axioms variance2_eq_maVariance
end Joint.Runs
