import TraceScore
import InverseFrame
import SpectrumBounds
open Finset Classical Matrix
open scoped InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot
variable {I K L : Type} [Fintype I] [DecidableEq I] [Fintype L]

def packet (X : L → Mx I) (v : L → ℝ) (n : ℕ) : Tensor (Fin n) I :=
  ∑ l, (v l:ℂ) • purePower (Fin n) (X l)

variable {X : L → Mx I} {d : K → ℕ} {w : K → L → ℝ} {g : K → ℝ}

lemma packet_eval (a n : ℕ) (v : L → ℝ) {Y : Mx I} (hy : Y.IsHermitian) :
    (⟪purePower (Fin n) Y, applyKernel (gram a) (packet X v n)⟫_ℂ).re =
      ∑ l, v l * (Gram.coeff a (X l*Y) n).re := by
  simp only [packet, map_sum, map_smul, inner_sum, inner_smul_right, Complex.re_sum]
  exact sum_congr rfl fun l _ => by rw [coefficient_pair,hy.eq,Complex.re_ofReal_mul]

lemma packet_pair (a n : ℕ) (v u : L → ℝ) (hx : ∀ l, (X l).IsHermitian) :
    (⟪packet X v n, applyKernel (gram a) (packet X u n)⟫_ℂ).re =
      ∑ l, ∑ r, u l * (v r * (Gram.coeff a (X l*X r) n).re) := by
  rw [packet, sum_inner,Complex.re_sum, sum_comm (f := fun l r =>
    u l * (v r * (Gram.coeff a (X l*X r) n).re))]
  apply sum_congr rfl
  intro r _
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    packet_eval _ _ _ (hx r),mul_sum]
  exact sum_congr rfl fun l _ => mul_left_comm _ _ _

theorem packet_diagonal (a : ℕ) (hx : ∀ l, (X l).IsHermitian)
    (eig : ∀ k, applyKernel (gram a) (packet X (w k) (d k)) =
      (g k:ℂ) • packet X (w k) (d k))
    (ortho : ∀ k j, d k = d j →
      (⟪packet X (w j) (d k),packet X (w k) (d k)⟫_ℂ).re = if k=j then 1 else 0) :
    ∀ k j, Inverse.kernelMatrix a X d w k j = if k=j then g k else 0 := by
  intro k j
  by_cases h : d k = d j
  · simp only [Inverse.kernelMatrix,← h,if_true]
    rw [←packet_pair _ _ _ _ hx,eig k,inner_smul_right,Complex.re_ofReal_mul,ortho k j h]
    split <;> simp
  · have hn : k ≠ j := fun e => h (congrArg d e)
    simp [Inverse.kernelMatrix,h,hn]

theorem packet_coordinate (a : ℕ) {Y : Mx I} (hy : Y.IsHermitian)
    (eig : ∀ k, applyKernel (gram a) (packet X (w k) (d k)) =
      (g k:ℂ) • packet X (w k) (d k)) (k : K) :
    Inverse.coordinate a X d w Y k =
      g k * (⟪purePower (Fin (d k)) Y,packet X (w k) (d k)⟫_ℂ).re := by
  rw [Inverse.coordinate,← packet_eval _ _ _ hy,eig k,inner_smul_right,Complex.re_ofReal_mul]

#print axioms packet_diagonal
#print axioms packet_coordinate
end PriorCheck.TraceGram
