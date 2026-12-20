import InverseRay
import GramJet
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open Wish
variable {I K L : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype L]
set_option maxHeartbeats 1200000

def score (C : Type) [Fintype C] (X : Mx I) (n : ℕ) := Gram.jet (ray C X) n

theorem score_pair (C : Type) [Fintype C] {X Y : Mx I} (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (m n : ℕ) :
    ⟪score C X m, score C Y n⟫_ℝ =
      if m = n then (Gram.coeff (Fintype.card C) (X*Y) n).re else 0 :=
  Gram.jet_pair (ray_pair C hx hx) (Gram.anKernel _ _)
    (ray_pair C hy hy) (Gram.anKernel _ _) (ray_pair C hx hy) (Gram.anKernel _ _) m n

theorem score_response (C : Type) [Fintype C] {X : Mx I} (hx : X.IsHermitian) :
    ∀ᶠ Y in 𝓝 (0 : Mx I), Y.IsHermitian → ∀ n,
      ⟪score C X n, lvec C (1+Y)⟫_ℝ = (Gram.coeff (Fintype.card C) (X*Y) n).re := by
  filter_upwards [fixed_ray C hx] with Y h hy n
  exact Gram.jet_eval (ray_pair C hx hx) (Gram.anKernel _ _) (Gram.anKernel _ _) (h hy) n

def basis (C : Type) [Fintype C] (X : L → Mx I) (d : K → ℕ) (w : K → L → ℝ)
    (k : K) := ∑ l, w k l • score C (X l) (d k)

def kernelMatrix (a : ℕ) (X : L → Mx I) (d : K → ℕ) (w : K → L → ℝ) (k j : K) :=
  ∑ l, ∑ r, w k l * (w j r * (if d k = d j then
      (Gram.coeff a (X l*X r) (d j)).re else 0))

def coordinate (a : ℕ) (X : L → Mx I) (d : K → ℕ) (w : K → L → ℝ) (Y : Mx I) (k : K) :=
  ∑ l, w k l * (Gram.coeff a (X l*Y) (d k)).re

variable {X : L → Mx I}

omit [Fintype K] in
theorem basis_gram (C : Type) [Fintype C] (hx : ∀ l, (X l).IsHermitian)
    (d : K → ℕ) (w : K → L → ℝ) (k j : K) :
    ⟪basis C X d w k,basis C X d w j⟫_ℝ = kernelMatrix (Fintype.card C) X d w k j := by
  simp only [basis,kernelMatrix,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,score_pair C (hx _) (hx _),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype K] in
theorem basis_mixed (C : Type) [Fintype C] (hx : ∀ l, (X l).IsHermitian)
    (d : K → ℕ) (w : K → L → ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Mx I), Y.IsHermitian → ∀ k,
      ⟪basis C X d w k,lvec C (1+Y)⟫_ℝ = coordinate (Fintype.card C) X d w Y k := by
  filter_upwards [eventually_all.mpr (fun l => score_response C (hx l))] with Y h hy k
  simp only [basis,coordinate,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun l _ => by rw [h l hy]

#print axioms score_pair
#print axioms score_response
#print axioms basis_gram
#print axioms basis_mixed
end PriorCheck.Inverse