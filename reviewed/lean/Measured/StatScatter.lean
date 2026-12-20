import StatLinear
open Finset MeasureTheory LinearCode.Gauss LinearCode.Gauss.Normal
open scoped ComplexConjugate
noncomputable section
namespace PriorCheck.Stat
variable {I D T : Type} {N : ℕ}

abbrev Entry (I : Type) := I × I × Bool

def scatter (x : Fin N → I → ℝ) (p : Entry I) : ℝ :=
  ∑ l, let z := fromReal N x l
       let a := conj (z p.1) * z p.2.1
       if p.2.2 then a.im else a.re

lemma scatter_meas : Measurable (scatter (N:=N) (I:=I)) := by
  refine measurable_pi_lambda _ fun p => ?_
  unfold scatter fromReal pair
  apply Finset.measurable_sum
  intro l _
  split <;> simp [Complex.mul_re, Complex.mul_im] <;> fun_prop

lemma psum {K : Type} (s : Finset K) (f : K → Fn T) (p : ∀ k, Poly (f k)) :
    Poly (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (I:=T) 0)
  | insert i s h ih => simpa only [sum_insert h] using (p i).add ih

lemma plin {f g : Fn T} (p : Poly f) (q : Poly g) :
    Poly (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using p.add ((Poly.const (-1)).mul q)

lemma psub {f : Fn I} (p : Poly f) (y : (T → ℝ) → I → ℝ)
    (q : ∀ i, Poly (fun x => y x i)) : Poly (fun x => f (y x)) := by
  induction p with
  | const a => exact .const _
  | coord i => exact q i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma pscatter (y : (T → ℝ) → Fin N → I → ℝ)
    (q : ∀ j i, Poly (fun x => y x j i)) (p : Entry I) :
    Poly (fun x => scatter (y x) p) := by
  have h (j : Fin (N/2)) (b : Bool) (i : I) :
      Poly (fun x => y x (slot N (j,b)) i / Real.sqrt 2) := by
    simpa only [div_eq_mul_inv] using (q (slot N (j,b)) i).mul (Poly.const (Real.sqrt 2)⁻¹)
  obtain ⟨i,k,b⟩ := p
  have neg {f : Fn T} (v : Poly f) : Poly (fun x => - f x) := by
    simpa using (Poly.const (-1)).mul v
  cases b <;> simp [scatter,fromReal,pair,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im] <;> apply psum
  · intro j
    exact ((h j false i).mul (h j false k)).add ((h j true i).mul (h j true k))
  · intro j
    exact ((h j false i).mul (h j true k)).add (neg ((h j true i).mul (h j false k)))

#print axioms scatter_meas
#print axioms pscatter
end PriorCheck.Stat