import TraceParts
import SpectrumBridge
import InverseComponents
open Finset Classical Matrix Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot Inverse
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000

def evaluate {n : ℕ} (f : Tensor (Fin n) I) (Y : Mx I) : ℝ :=
  (⟪purePower (Fin n) Y, f⟫_ℂ).re

lemma finite_gram {S D : Type} [Fintype S] [Fintype D] [DecidableEq D] [r : LinearOrder S]
    [q : DecidableEq S] {a m : ℕ} (hm : 0 < m) (hma : m < a) {f : Tensor S D}
    (hf : f ∈ LinearMap.range (applyKernel (Slot.gram m))) (hs : ∀ p, move p f = f) :
    ∃ (L : Type) (_ : Fintype L) (X : L → Mx D) (w : L → ℂ), (∀ l, (X l).IsHermitian) ∧
      applyKernel (Slot.gram a) (∑ l, w l • purePower S (X l)) = f ∧
      (⟪f,∑ l, w l • purePower S (X l)⟫_ℂ).re ≤
        (Fintype.card S).factorial / ((a:ℝ) - m)^Fintype.card S * ‖f‖^2 := by
  have h : q = r.toDecidableEq := Subsingleton.elim _ _
  subst q
  rw [gram_range] at hf
  exact finite_preimage hm hma hf hs

theorem components (C : Type) [Fintype C] {m M : ℕ} (hm : 0 < m)
    (ha : m < Fintype.card C) (f : ∀ k : Fin M, Tensor (Fin (k.val+1)) I)
    (hf : ∀ k, f k ∈ LinearMap.range (applyKernel (Slot.gram m)))
    (hs : ∀ k p, move p (f k) = f k) :
    Components C (fun k => evaluate (f k))
      (fun k => ((k.val+1).factorial:ℝ) / ((Fintype.card C:ℝ) - m)^(k.val+1) * ‖f k‖^2) := by
  choose L inst X w hx he hb using fun k => finite_gram hm ha (hf k) (hs k)
  letI (k : Fin M) : Fintype (L k) := inst k
  let W := fun k (l : L k) => (w k l).re
  let x := fun k => ∑ l, W k l • score C (X k l) (k.val+1)
  refine ⟨x,?_,?_,?_,?_,?_⟩
  · intro k
    exact basis_poly C (hx k) (fun _ : Unit => k.val+1) (fun _ => W k) ()
  · intro k
    change evaluate (f k) 0 = 0
    rw [← he k, evaluate, real_eval _ _ (hx k) _ isHermitian_zero]
    exact coordinate_zero C (hx k) (fun _ : Unit => k.val+1) (fun _ => W k) () (Nat.succ_pos _)
  · intro k
    filter_upwards [eventually_all.mpr (fun l => score_response C (hx k l))] with Y z hy
    rw [← he k,evaluate,real_eval _ _ (hx k) _ hy]
    simp only [x,sum_inner,real_inner_smul_left,W]
    exact sum_congr rfl fun l _ => by rw [z l hy]
  · intro k
    have b := hb k
    rw [Fintype.card_fin,← he k] at b
    dsimp only
    rw [← he k,←real_inner_self_eq_norm_sq]
    refine le_trans ?_ ((real_energy _ _ (hx k) (w k)).trans b)
    rw [packet_pair _ _ _ _ (hx k)]
    have q := basis_gram C (hx k) (fun _ : Unit => k.val+1) (fun _ => W k) () ()
    simp only [kernelMatrix, if_true] at q
    exact q.le
  · intro k j h
    have ne : k.val + 1 ≠ j.val + 1 := by omega
    simp only [x,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
      score_pair C (hx k _) (hx j _),if_neg ne,mul_zero,sum_const_zero]

#print axioms components
end PriorCheck.TraceGram
