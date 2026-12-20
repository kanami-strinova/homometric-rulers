import Conservative
open Finset
noncomputable section
namespace LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {J : Finset I} {f g : Fn I}

def monomial (e : I → ℕ) (x : I → ℝ) := ∏ j, x j ^ e j

inductive Expansion (J : Finset I) : Fn I → Prop
  | term (a : ℝ) (e : I → ℕ) (outside : ∀ i ∉ J, e i = 0) :
      Expansion J (fun x => a * monomial e x)
  | add {f g} : Expansion J f → Expansion J g → Expansion J (fun x => f x + g x)

lemma Expansion.mul (a : Expansion J f) (b : Expansion J g) :
    Expansion J (fun x => f x * g x) := by
  induction a with
  | term v d u =>
    induction b with
    | term w e h =>
      convert Expansion.term (J:=J) (v*w) (fun i => d i + e i)
        (fun i hi => by simp [u i hi,h i hi]) using 1
      funext x
      simp only [monomial,pow_add,prod_mul_distrib]
      ring
    | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh

lemma Expansion.const (J : Finset I) (c : ℝ) : Expansion J (fun _ => c) := by
  simpa [monomial] using Expansion.term (J:=J) c (fun _ => 0) (fun _ _ => rfl)

variable [DecidableEq I]
def axis (i : I) (k : ℕ) (j : I) : ℕ := if j = i then k else 0

lemma at_axis (x : I → ℝ) (i : I) (k : ℕ) : monomial (axis i k) x = x i ^ k := by
  unfold monomial
  rw [prod_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,h]
  · simp

lemma mask_expand (J : Finset I) (p : Poly f) :
    Expansion J (fun x => f (fun i => if i ∈ J then x i else 0)) := by
  induction p with
  | const c => exact Expansion.const J c
  | coord i =>
    by_cases h : i ∈ J
    · have ne (j : I) (hj : j ∉ J) : j ≠ i := fun e => hj (e.symm ▸ h)
      simpa [h,at_axis] using Expansion.term (J:=J) 1 (axis i 1)
        (fun j hj => by simp [axis,ne j hj])
    · simpa [h] using Expansion.const J 0
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

lemma expand (p : Poly f) : Expansion univ f := by
  classical
  simpa using mask_expand univ p

lemma expand_free (i : I) (p : Free i f) : Expansion (univ.erase i) f := by
  have e : (fun x : I → ℝ => f (fun j => if j ∈ univ.erase i then x j else 0)) = f := by
    funext x
    apply p.2
    intro j ne
    simp [ne]
  rw [← e]
  exact mask_expand _ p.1

#print axioms expand_free
end LinearCode.Gauss.Normal