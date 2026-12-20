import ScatterObserved
import WishResponse
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {C I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
  {A : Mx I} {p : K → Fn (Axis I)} {g : K → ℝ}
set_option maxHeartbeats 800000

/-- Only positive eigenvalues are indexed. Terms with zero eigenvalue
    are omitted from both the input coordinates and this sum. -/
def synth (p : K → Fn (Axis I)) (g c : K → ℝ) : Fn (Axis I) :=
  fun x => ∑ k, (c k / g k) * p k x

omit [Fintype I] [DecidableEq I] in
lemma synth_poly (hp : ∀ k, Poly (p k)) (g c : K → ℝ) :
    Poly (synth p g c) :=
  Stat.psum univ (fun k x => (c k / g k) * p k x)
    (fun k => (Poly.const _).mul (hp k))

variable [Fintype C]
def mean (C : Type) [Fintype C] (A : Mx I) (P : Fn (Axis I)) :=
  ∫ Z, P (scatter Z) ∂law C A

def inner (C : Type) [Fintype C] (A : Mx I) (P Q : Fn (Axis I)) :=
  mean C A (fun x => P x * Q x)

omit [Fintype K] in
lemma inner_swap (C : Type) [Fintype C] (A : Mx I) (P Q : Fn (Axis I)) :
    inner C A P Q = inner C A Q P := by
  simp only [inner,mul_comm]

lemma mean_synth (C : Type) [Fintype C] (ha : A.PosDef) (hp : ∀ k, Poly (p k))
    (g c : K → ℝ) :
    mean C A (synth p g c) = ∑ k, (c k / g k) * mean C A (p k) := by
  unfold mean synth
  rw [integral_finset_sum _ (fun k _ => (wish_poly_int C ha (hp k)).const_mul _)]
  simp only [integral_const_mul]

lemma inner_synth (C : Type) [Fintype C] (ha : A.PosDef) (hp : ∀ k, Poly (p k))
    {Q : Fn (Axis I)} (hq : Poly Q) (g c : K → ℝ) :
    inner C A (synth p g c) Q = ∑ k, (c k / g k) * inner C A (p k) Q := by
  simp only [inner,synth,sum_mul,mul_assoc]
  exact mean_synth C ha (p:=fun k x => p k x * Q x) (fun k => (hp k).mul hq) g c

/-- Gram data are computed under the actual law, with scatter evaluated on samples. -/
structure Spectrum (C : Type) [Fintype C] (A : Mx I) (p : K → Fn (Axis I))
    (g : K → ℝ) : Prop where
  pos : A.PosDef
  poly : ∀ k, Poly (p k)
  positive : ∀ k, 0 < g k
  diag : ∀ k l, inner C A (p k) (p l) = if k = l then g k else 0

lemma coefficients (s : Spectrum C A p g) (c : K → ℝ) (l : K) :
    inner C A (synth p g c) (p l) = c l := by
  classical
  simp only [inner_synth C s.pos s.poly (s.poly l),s.diag,mul_ite,mul_zero,Fintype.sum_ite_eq']
  exact div_mul_cancel₀ _ (s.positive l).ne'

theorem variance (s : Spectrum C A p g) (c : K → ℝ) :
    mean C A (fun x => (synth p g c x)^2) = ∑ k, (c k)^2 / g k := by
  simp only [sq]
  change inner C A (synth p g c) (synth p g c) = _
  rw [inner_synth C s.pos s.poly (synth_poly s.poly _ _)]
  apply sum_congr rfl
  intro k _
  rw [inner_swap,coefficients s]
  ring

theorem shifted_square (s : Spectrum C A p g) (c : K → ℝ)
    (zero : mean C A (synth p g c) = 0) (d : ℝ) :
    mean C A (fun x => (d + synth p g c x)^2) = d^2 + ∑ k, (c k)^2 / g k := by
  have a := wish_poly_int C s.pos (synth_poly s.poly g c)
  have b := wish_poly_int C s.pos ((synth_poly s.poly g c).pow 2)
  have q := variance s c
  letI := Wish.law_prob C s.pos
  unfold mean at zero q ⊢
  simp_rw [add_sq]
  have h : Integrable (fun Z => d^2 + 2*d*synth p g c (scatter Z)) (law C A) :=
    (integrable_const (d^2)).add (a.const_mul (2*d))
  change (∫ Z, (synth p g c (scatter Z))^2 ∂law C A) = _ at q
  rw [integral_add h b,
    integral_add (integrable_const _) (a.const_mul _),integral_const_mul,zero,q]
  simp

#print axioms coefficients
#print axioms variance
#print axioms shifted_square
end PriorCheck.Inverse