import StatScatter
import ForwardLimit
open Finset MeasureTheory LinearCode.Gauss LinearCode.Gauss.Normal PriorCheck.Pass
noncomputable section
namespace PriorCheck.Stat
variable {I D J : Type} [Fintype D] [Fintype J] {N : ℕ}

def observe (N : ℕ) (A : I → D → ℝ) (g : Fin N × D → ℝ) (l : Fin N) :=
  realLin A (fun d => g (l,d))

theorem sample_law (N : ℕ) (A : I → D → ℝ) :
    MeasurePreserving (observe N A) (law (Fin N × D)) (iid (realNormal A) (Fin N)) := by
  have tr : MeasurePreserving (realLin A) (law D) (realNormal A) := ⟨realLin_meas _,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin N => law D) (fun _ => realNormal A)
    (f:=fun _ => realLin A) (fun _ => tr)).comp
      (group_samples (ProbabilityTheory.gaussianReal 0 1) (id : Fin N × D → Fin N × D)
        Function.injective_id)

lemma obs_poly (N : ℕ) (A : I → D → ℝ) (l : Fin N) (i : I) :
    Poly (fun x => observe N A x l i) :=
  psum univ (fun d x => A i d * x (l,d)) (fun _ => (Poly.const _).mul (.coord _))

lemma pm {f : Fn I} (h : Poly f) : Measurable f := by
  induction h with
  | const => exact measurable_const
  | coord i => exact measurable_pi_apply i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma scatter_int (N : ℕ) (A : I → D → ℝ) {f : Fn (Entry I)} (p : Poly f) :
    Integrable (fun x => f (scatter x)) (iid (realNormal A) (Fin N)) := by
  have mp := sample_law N A
  apply (mp.integrable_comp ((pm p).comp scatter_meas).aestronglyMeasurable).mp
  exact poly_int (psub p _ (pscatter _ (obs_poly N A)))

def term (N : ℕ) (P : ℕ → J → Fn (Entry I)) (k : ℕ) (x : Fin N → I → ℝ) (i : J) :=
  P k i (scatter x)

omit [Fintype J] in
lemma term_meas (N : ℕ) {P : ℕ → J → Fn (Entry I)} (p : ∀ k i, Poly (P k i)) (k : ℕ) :
    Measurable (term N P k) :=
  measurable_pi_lambda _ (fun i => (pm (p k i)).comp scatter_meas)

theorem finite_loss (N : ℕ) (A : I → D → ℝ) {P : ℕ → J → Fn (Entry I)}
    (p : ∀ k i, Poly (P k i)) (v : J → ℝ) (d : ℕ) :
    Integrable (sqLoss v (partialRule (term N P) d)) (iid (realNormal A) (Fin N)) := by
  let f := fun i x => ((∑ k ∈ range d, P k i x) - v i)^2
  have a (i : J) : Poly (f i) :=
    (plin (psum _ (fun k => P k i) (fun k => p k i)) (.const _)).pow 2
  exact scatter_int N A (psum univ f a)

open Filter

/-- For arbitrary scatter polynomials, these two numerical estimates suffice.
No measurability or integrability hypothesis on the statistic or its loss is needed. -/
theorem common_scatter (N : ℕ) {P : ℕ → J → Fn (Entry I)} (p : ∀ k i, Poly (P k i)) :
    ∃ T : (Fin N → I → ℝ) → J → ℝ, Measurable T ∧
    ∀ (D : Type) [Fintype D] (A : I → D → ℝ),
    let ν := iid (realNormal A) (Fin N)
    (∃ (a b M : ℝ) (u : ℕ → ℕ → ℝ),
      a^2 ≤ (1/2:ℝ)^2 ∧ 0 ≤ M ∧
      (∀ j l, l.factorial*(u j l)^2 ≤ (a^2)^j * (b^2)^l) ∧
      ∀ k i, Real.sqrt (∫ x, (term N P k x i)^2 ∂ν) ≤ M * ∑ j ∈ range (k+1), u j (k-j)) →
    (∀ᵐ x ∂ν, ∀ i, Summable (fun k => |term N P k x i|) ∧
        Tendsto (fun d => partialRule (term N P) d x i) atTop (nhds (T x i))) ∧
    ∀ (v : J → ℝ) (B : ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
        (∫ x, sqLoss v (partialRule (term N P) d) x ∂ν) ≤ B+ε) →
      Integrable (sqLoss v T) ν ∧ (∫ x, sqLoss v T x ∂ν) ≤ B := by
  obtain ⟨T,m,w⟩ := common_rule (term_meas N p)
  refine ⟨T,m,?_⟩
  intro D _ A ν h
  obtain ⟨a,b,M,u,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨cv,bd⟩ := w ν ⟨a,b,M,u,h₁,h₂,h₃, fun k i =>
    ⟨scatter_int N A ((p k i).pow 2),h₄ k i⟩⟩
  exact ⟨cv,fun v B => bd v B (finite_loss N A p v)⟩

#print axioms common_scatter
#print axioms sample_law
#print axioms scatter_int
#print axioms finite_loss
end PriorCheck.Stat