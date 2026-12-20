import StatLinear
open Finset MeasureTheory LinearCode.Gauss LinearCode.Gauss.Normal
noncomputable section
namespace PriorCheck.Stat
variable {I D : Type} [Fintype D]

lemma Gaussian_moment {f : Fn D} {b : ℝ} (h : Moment f b) :
    Integrable f (law D) ∧ (∫ x, f x ∂law D) = b := by
  obtain ⟨p,e⟩ := Null.eval (law_moments D) h
  have q := poly_int p
  have t : (fun x => f x - b + b) = f := by funext x; ring
  constructor
  · rw [←t]
    exact q.add (integrable_const b)
  · rw [←t,integral_add q (integrable_const b)]
    unfold expectation at e
    simp [e]

def cov (A : I → D → ℝ) (i j : I) := ∑ l, A i l * A j l

lemma centered (A : I → D → ℝ) (i : I) : Moment (fun x => realLin A x i) 0 := by
  have t (l : D) : Moment (fun x => x l) 0 := by
    simpa [Moment,noise,aux] using score_ibp l false (A i) 0
  simpa [realLin] using msum univ (fun l x => A i l * x l)
    (fun l => A i l * 0) (fun l _ => (t l).smul _)

lemma quadratic (A : I → D → ℝ) (i j : I) :
    Moment (fun x => realLin A x i * realLin A x j) (cov A i j) := by
  have t (l : D) : Moment (fun x => x l * realLin A x j) (A j l) := by
    simpa [Moment,noise,aux,score,fac,realLin] using score_ibp l false (A j) 1
  simpa only [realLin,sum_mul,mul_assoc,cov] using msum univ
    (fun l x => A i l * (x l * realLin A x j))
    (fun l => A i l * A j l) (fun l _ => (t l).smul _)

lemma real_moment (A : I → D → ℝ) (f : (I → ℝ) → ℝ) (hf : Measurable f) {b : ℝ}
    (h : Moment (f ∘ realLin A) b) :
    Integrable f (realNormal A) ∧ (∫ x, f x ∂realNormal A) = b := by
  have u : MeasurePreserving (realLin A) (law D) (realNormal A) := ⟨realLin_meas _,rfl⟩
  obtain ⟨hi,he⟩ := Gaussian_moment h
  refine ⟨(u.integrable_comp hf.aestronglyMeasurable).mp hi,?_⟩
  rw [realNormal,integral_map u.measurable.aemeasurable hf.aestronglyMeasurable]
  exact he

theorem real_centered (A : I → D → ℝ) (i : I) :
    Integrable (fun x => x i) (realNormal A) ∧ (∫ x, x i ∂realNormal A) = 0 :=
  real_moment A _ (measurable_pi_apply i) (centered A i)

theorem real_covariance (A : I → D → ℝ) (i j : I) :
    Integrable (fun x => x i * x j) (realNormal A) ∧
    (∫ x, x i * x j ∂realNormal A) = cov A i j :=
  real_moment A _ ((measurable_pi_apply i).mul (measurable_pi_apply j)) (quadratic A i j)

#print axioms real_centered
#print axioms real_covariance
end PriorCheck.Stat