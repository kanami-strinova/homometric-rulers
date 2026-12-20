import GaussianPoly
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

def noise (c : Bool) (z : ℝ) := if c then z^2-1 else z
def aux (c : Bool) (z : ℝ) := if c then z^2 else 1
def fac (c : Bool) : ℝ := if c then 2 else 1
def grad (c : Bool) (z : ℝ) := if c then 2*z else 1
def score (c : Bool) (w : I → ℝ) (x : I → ℝ) := ∑ j, w j * noise c (x j)

omit [Fintype I] in
lemma pscale (i : I) (b : ℝ) {f g : Fn I} (p : Part i f g) :
    Part i (fun x => b*f x) (fun x => b*g x) := by
  simpa using (pconst i b).mul p

omit [Fintype I] in
lemma pnoise (i : I) (c : Bool) :
    Part i (fun x => noise c (x i)) (fun x => grad c (x i)) := by
  cases c
  · simpa [noise,grad] using pcoord i
  simpa [noise,grad,sub_eq_add_neg] using ((pcoord i).pow 2).add (pconst i (-1))

omit [Fintype I] in
lemma pnoise' (i j : I) (h : j ≠ i) (c : Bool) :
    Part i (fun x => noise c (x j)) (fun _ => 0) := by
  cases c
  · simpa [noise] using pother h
  simpa [noise,sub_eq_add_neg] using ((pother h).pow 2).add (pconst i (-1))

lemma pscore (i : I) (c : Bool) (w : I → ℝ) :
    Part i (score c w) (fun x => w i * grad c (x i)) := by
  classical
  have part (s : Finset I) : i ∉ s →
      Part i (fun x => ∑ j ∈ s, w j*noise c (x j)) (fun _ => 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (fun _ : i ∉ (∅ : Finset I) => pconst i 0)
    | @insert j s hj ih =>
      intro hi
      have e : i ≠ j ∧ i ∉ s := by simpa using hi
      simpa [sum_insert hj] using
        (pscale i (w j) (pnoise' i j (Ne.symm e.1) c)).add (ih e.2)
  have h := (pscale i (w i) (pnoise i c)).add (part (univ.erase i) (by simp))
  simp only [add_zero] at h
  convert h using 1
  funext x
  exact (add_sum_erase _ (fun j => w j*noise c (x j)) (mem_univ i)).symm

theorem score_ibp (i : I) (c : Bool) (w : I → ℝ) (m : ℕ) :
    Null (fun x => noise c (x i) * score c w x ^ m -
      (fac c*m*w i) * (aux c (x i) * score c w x ^ (m-1))) := by
  have p := (pscore i c w).pow m
  cases c
  · convert p.ibp using 1
    funext x; simp [noise,fac,aux,grad];ring
  · convert ((pcoord i).mul p).ibp using 1
    funext x; simp [noise,fac,aux,grad];ring

omit [Fintype I] in
lemma identity_moment (i : I) (c : Bool) :
    Moment (fun x => aux c (x i)) 1 := by
  cases c
  · exact mconst _
  · unfold Moment
    convert (pcoord i).ibp using 1
    funext x; simp [aux];ring

#print axioms score_ibp
end LinearCode.Gauss
