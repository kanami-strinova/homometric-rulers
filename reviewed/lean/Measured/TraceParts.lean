import TraceReal
import GramPreimage
open Finset Classical Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
set_option maxHeartbeats 270000

omit [DecidableEq I] in
lemma split_weight (X : L → Mx I) (w : L → ℂ) (n : ℕ) :
    (∑ l, w l • purePower (Fin n) (X l)) =
    packet X (fun l => (w l).re) n + Complex.I • packet X (fun l => (w l).im) n := by
  rw [packet,packet,Finset.smul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [smul_smul, ← add_smul, mul_comm Complex.I,Complex.re_add_im]

lemma real_eval (a n : ℕ) {X : L → Mx I} (hx : ∀ l, (X l).IsHermitian)
    (w : L → ℂ) {Y : Mx I} (hy : Y.IsHermitian) :
    (⟪purePower (Fin n) Y, applyKernel (Slot.gram a)
      (∑ l, w l • purePower (Fin n) (X l))⟫_ℂ).re =
      ∑ l, (w l).re * (Gram.coeff a (X l * Y) n).re := by
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,Complex.re_sum]
  apply sum_congr rfl
  intro l _
  have h := congrArg Complex.im (coeff_real a (hx l) hy n)
  rw [Complex.conj_im] at h
  rw [coefficient_pair,hy.eq,Complex.mul_re,
    show (Gram.coeff a (X l * Y) n).im = 0 by linarith,mul_zero,sub_zero]

lemma re_add_i {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (G : E →ₗ[ℂ] E) (u v : E) (h : (⟪u,G v⟫_ℂ).im = 0)
    (j : (⟪v,G u⟫_ℂ).im = 0) (pos : 0 ≤ (⟪v,G v⟫_ℂ).re) :
    (⟪u,G u⟫_ℂ).re ≤ (⟪G (u+Complex.I • v),u+Complex.I • v⟫_ℂ).re := by
  conv_rhs => rw [←inner_conj_symm, Complex.conj_re]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im,h,j]
  linarith

lemma gram_nonneg {S D : Type} [Fintype S] [Fintype D] [r : LinearOrder S]
    [q : DecidableEq S] (a : ℕ) (v : Tensor S D) :
    0 ≤ (⟪v,applyKernel (Slot.gram a) v⟫_ℂ).re := by
  have h : q = r.toDecidableEq := Subsingleton.elim _ _
  subst q
  exact gram_pos a v

lemma real_energy (a n : ℕ) {X : L → Mx I} (hx : ∀ l, (X l).IsHermitian)
    (w : L → ℂ) :
    (⟪packet X (fun l => (w l).re) n, applyKernel (Slot.gram a)
      (packet X (fun l => (w l).re) n)⟫_ℂ).re ≤
    (⟪applyKernel (Slot.gram a) (∑ l, w l • purePower (Fin n) (X l)),
      ∑ l, w l • purePower (Fin n) (X l)⟫_ℂ).re := by
  rw [split_weight X w n]
  exact re_add_i (applyKernel (Slot.gram a)) (packet X (fun l => (w l).re) n)
    (packet X (fun l => (w l).im) n) (packet_real a n hx _ _) (packet_real a n hx _ _)
    (gram_nonneg a (packet X (fun l => (w l).im) n))

#print axioms real_eval
#print axioms real_energy
end PriorCheck.TraceGram
