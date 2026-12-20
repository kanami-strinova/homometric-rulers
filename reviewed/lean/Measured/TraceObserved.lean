import TraceComponents
import TraceFactor
import InverseReal
open Finset Classical Matrix Filter MeasureTheory
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open LinearCode.Gauss Scatter Slot Inverse
open Wish (Mx)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1250000

def root (A : Mx I) : Mx I :=
  if h : A.PosDef then (Wish.factor_cov h).choose else 0

lemma root_spec (A : Mx I) (h : A.PosDef) : IsUnit (root A) ∧ root A * (root A)ᴴ = A := by
  rw [root,dif_pos h]
  exact (Wish.factor_cov h).choose_spec

/-- Actual real data. Only the local tensor expansion, its permutation symmetry
and membership in the m-column Gram range are required. -/
theorem observed {N m M : ℕ} (hm : 0 < m) (ha : m < N/2)
    (T : Mx I → J → ℝ)
    (f : Mx I → J → ∀ k : Fin M, Tensor (Fin (k.val+1)) I)
    (hf : ∀ A : Mx I, A.PosDef → ∀ i k, f A i k ∈ LinearMap.range (applyKernel (Slot.gram m)))
    (hs : ∀ A : Mx I, A.PosDef → ∀ i k p, move p (f A i k) = f A i k)
    (ht : ∀ A : Mx I, A.PosDef → ∀ i, ∀ᶠ B in 𝓝 A, B.PosDef →
      T B i = T A i + ∑ k, evaluate (f A i k) (white (root A) B - 1)) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let x := fun (y : Fin N → I → ℝ) i => p i (Stat.scatter y)
      Measurable x ∧
      ∀ (S : Matrix I I ℝ) (h : S.PosDef),
        (∀ i, Integrable (fun y => x y i) (Stat.observations h N) ∧
          (∫ y, x y i ∂Stat.observations h N) = T (Stat.embed S) i) ∧
        ∀ v : J → ℝ,
          Integrable (fun y => ∑ i, (x y i - v i)^2) (Stat.observations h N) ∧
          (∫ y, ∑ i, (x y i - v i)^2 ∂Stat.observations h N) ≤
          (∑ i, (T (Stat.embed S) i - v i)^2) +
            ∑ i, ∑ k : Fin M, ((k.val+1).factorial:ℝ) /
              (((N/2:ℕ):ℝ)-m)^(k.val+1) * ‖f (Stat.embed S) i k‖^2 := by
  refine components_real (u:=fun A i k => evaluate (f A i k))
    (b:=fun A i k => ((k.val+1).factorial:ℝ) / (((N/2:ℕ):ℝ)-m)^(k.val+1) *
      ‖f A i k‖^2) N root_spec ?_ ht
  intro A h i
  simpa only [Fintype.card_fin] using components (Fin (N/2)) hm
    (by simpa only [Fintype.card_fin] using ha) (f A i) (hf A h i) (hs A h i)

#print axioms observed
end PriorCheck.TraceGram
