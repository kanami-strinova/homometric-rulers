import TraceObserved
import TraceReverse
open Finset Classical Matrix Filter MeasureTheory
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open LinearCode.Gauss Scatter Slot Inverse
open Wish (Mx)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1250000

omit [DecidableEq I] in
lemma signed_both {m n : ℕ} (A B : I → I → ℂ) {h : Tensor (Fin n) I}
    (hs : signed m h) : signed m (applyKernel (both A B) h) := by
  obtain ⟨v,rfl⟩ := hs
  exact ⟨_,(kernel_raw true m univ (both_equivariant A B) v).symm⟩

/-- Fully data-level forward inequality for the class defined by the three
deterministic coefficient hypotheses below. The bound is per true covariance. -/
theorem finite_forward {N n M : ℕ} (hn : 256 ≤ n) (block : n ≤ 4*N)
    (T : Mx I → J → ℝ)
    (f : Mx I → J → ∀ k : Fin M, Tensor (Fin (k.val+1)) I)
    (hf : ∀ A : Mx I, A.PosDef → ∀ i k, f A i k ∈ LinearMap.range (applyKernel (Slot.gram (n/32))))
    (hs : ∀ A : Mx I, A.PosDef → ∀ i k p, move p (f A i k) = f A i k)
    (ht : ∀ A : Mx I, A.PosDef → ∀ i, ∀ᶠ B in 𝓝 A, B.PosDef →
      T B i = T A i + ∑ k, evaluate (f A i k) (white (root A) B - 1)) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let x := fun (y : Fin N → I → ℝ) i => p i (Stat.scatter y)
      Measurable x ∧
      ∀ (S : Matrix I I ℝ) (h : S.PosDef),
        (∀ i, Integrable (fun y => x y i) (Stat.observations h N) ∧
          (∫ y, x y i ∂Stat.observations h N) = T (Stat.embed S) i) ∧
        ∀ (v : J → ℝ) (D : Fin M → ℝ),
          (∀ k, (∑ i, ‖f (Stat.embed S) i k‖^2) ≤ (9:ℝ)^(k.val+1) * D k) →
          Integrable (fun y => ∑ i, (x y i - v i)^2) (Stat.observations h N) ∧
          (∫ y, ∑ i, (x y i - v i)^2 ∂Stat.observations h N) ≤
          (∑ i, (T (Stat.embed S) i - v i)^2) +
            ∑ k : Fin M, ((k.val+1).factorial:ℝ) * (100/(n:ℝ))^(k.val+1) * D k := by
  have hm : 0 < n/32 := by omega
  have ha : n/32 < N/2 := by omega
  have sub : 0 < ((N/2:ℕ):ℝ) - (n/32:ℕ) := sub_pos.mpr (by exact_mod_cast ha)
  obtain ⟨p,pol,meas,r⟩ := observed hm ha T f hf hs ht
  refine ⟨p,pol,meas,fun S h => ⟨(r S h).1,fun v D e => ?_⟩⟩
  obtain ⟨hi,le⟩ := (r S h).2 v
  refine ⟨hi,le.trans (add_le_add le_rfl ?_)⟩
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  have hD : 0 ≤ D k := by
    have a := (sum_nonneg (fun i (_ : i ∈ univ) =>
      sq_nonneg ‖f (Stat.embed S) i k‖)).trans (e k)
    exact nonneg_of_mul_nonneg_right a (by positivity)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (e k) (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (inverse_floor hn block _) hD

#print axioms finite_forward
#print axioms signed_both
end PriorCheck.TraceGram
