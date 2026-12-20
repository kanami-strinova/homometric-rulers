import InverseJet
import InverseTransfer
import TraceScore
import GramSeries
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C K L : Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype L]
    {A R : Mx I} {X : L → Mx I} {d : K → ℕ} {w : K → L → ℝ} {g : K → ℝ}
set_option maxHeartbeats 1400000

theorem likelihood_series (C : Type) [Fintype C] {H : Mx I} (h : H.IsHermitian) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasSum (fun n => t^n • score C H n) (lvec C (1+t • H)) :=
  Gram.jet_hasSum (ray_pair C h h) (Gram.anKernel _ _)

omit [Fintype L] in
lemma rep_sum (f : L → Space I C) (p : L → Fn (Axis I)) (h : ∀ l, Represents (f l) (p l))
    (a : L → ℝ) (s : Finset L) :
    Represents (∑ l ∈ s, a l • f l) (fun x => ∑ l ∈ s, a l * p l x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    unfold Represents
    filter_upwards [Lp.coeFn_add (a i • f i) (∑ l ∈ s, a l • f l),
      Lp.coeFn_smul (a i) (f i),h i,ih] with Z e u v t
    simp only [e,Pi.add_apply,u,Pi.smul_apply,v,smul_eq_mul,t]

theorem basis_poly (C : Type) [Fintype C] (hx : ∀ l, (X l).IsHermitian)
    (d : K → ℕ) (w : K → L → ℝ) (k : K) :
    ∃ p, Poly p ∧ Represents (basis C X d w k) p := by
  choose p h e using fun l => TraceGram.jet_poly C (hx l) (d k)
  exact ⟨_,Stat.psum _ (fun l x => w k l * p l x) (fun l => (Poly.const _).mul (h l)),
    rep_sum (fun l => score C (X l) (d k)) p e (w k) univ⟩

lemma coordinate_zero (C : Type) [Fintype C] (hx : ∀ l, (X l).IsHermitian)
    (d : K → ℕ) (w : K → L → ℝ) (k : K) (hd : 0 < d k) :
    coordinate (Fintype.card C) X d w 0 k = 0 := by
  rw [← (basis_mixed C hx d w).self_of_nhds isHermitian_zero k,add_zero,basis,sum_inner]
  apply sum_eq_zero
  intro l _
  have z : score C (X l) 0 = lvec C (1 : Mx I) := by
    change lvec C (1+(0:ℝ) • X l) = _
    rw [zero_smul,add_zero]
  rw [real_inner_smul_left,←z,score_pair C (hx l) (hx l),if_neg hd.ne',mul_zero]

def normalized (a : ℕ) (X : L → Mx I) (d : K → ℕ) (w : K → L → ℝ) (g : K → ℝ)
    (R B : Mx I) (k : K) :=
  coordinate a X d w (white R B - 1) k / g k

/-- No statistical input: the only equalities required for the spectrum are finite
    expressions in derivatives of a determinant, evaluated at zero. -/
theorem construct (C : Type) [Fintype C] (hr : IsUnit R) (eq : R * Rᴴ = A)
    (hx : ∀ l, (X l).IsHermitian) (hd : ∀ k, 0 < d k) (pos : ∀ k, 0 < g k)
    (diag : ∀ k j, kernelMatrix (Fintype.card C) X d w k j = if k = j then g k else 0) :
    ∃ p, Frame C A p g (normalized (Fintype.card C) X d w g R) := by
  choose p h e using basis_poly C hx d w
  let u := fun Y k => coordinate (Fintype.card C) X d w Y k / g k
  refine ⟨_,frame_of_basis (u:=u) hr eq h e pos
    (fun k j => (basis_gram C hx d w k j).trans (diag k j)) ?_ ?_⟩
  · intro k
    simp only [u,coordinate_zero C hx d w k (hd k),zero_div]
  · filter_upwards [basis_mixed C hx d w] with Y a hy k
    exact (a hy k).trans (mul_div_cancel₀ _ (pos k).ne').symm

#print axioms basis_poly
#print axioms construct
#print axioms likelihood_series
end PriorCheck.Inverse