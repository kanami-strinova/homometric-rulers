import GramTrace
import NormalCentered
import Mathlib.Analysis.Analytic.IsolatedZeros
open Finset Filter
open scoped Topology
noncomputable section
namespace PriorCheck.TraceGram
open LinearCode.Gauss
variable {I : Type}
set_option maxHeartbeats 1100000

/-- Functions with analytic scalar coefficients, polynomial variables, and
    exponentials whose exponents vanish at the expansion point. -/
inductive Family : (ℝ → Fn I) → Prop
  | scalar {c : ℝ → ℝ} : AnalyticAt ℝ c 0 → Family (fun t _ => c t)
  | variableAt (i : I) : Family (fun _ x => x i)
  | add {f g} : Family f → Family g → Family (fun t x => f t x + g t x)
  | mul {f g} : Family f → Family g → Family (fun t x => f t x * g t x)
  | exp {f} : Family f → (∀ x, f 0 x = 0) → Family (fun t x => Real.exp (f t x))

variable {f : ℝ → Fn I}

lemma Family.base (p : Family f) : Poly (f 0) := by
  induction p with
  | scalar => exact .const _
  | variableAt i => exact .coord i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | exp _ z _ => simpa [z] using (Poly.const (I:=I) 1)

lemma Family.analytic (p : Family f) (x : I → ℝ) :
    AnalyticAt ℝ (fun t => f t x) 0 := by
  induction p with
  | scalar h => exact h
  | variableAt i => exact analyticAt_const
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | exp _ _ a => exact a.rexp

lemma Family.differentiated (p : Family f) :
    ∃ g, Family g ∧ ∀ x, ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => f s x) (g t x) t := by
  induction p with
  | scalar h =>
    exact ⟨_,.scalar h.deriv,fun _ => h.eventually_analyticAt.mono
      (fun _ a => a.differentiableAt.hasDerivAt)⟩
  | variableAt i =>
    exact ⟨_,.scalar (analyticAt_const (v:=(0:ℝ))),fun x => Eventually.of_forall
      (fun t => hasDerivAt_const t (x i))⟩
  | add _ _ a b =>
    obtain ⟨g,A,u⟩ := a
    obtain ⟨h,B,v⟩ := b
    exact ⟨_,A.add B,fun x => ((u x).and (v x)).mono (fun _ t => t.1.add t.2)⟩
  | mul p q a b =>
    obtain ⟨g,A,u⟩ := a
    obtain ⟨h,B,v⟩ := b
    exact ⟨_,(A.mul q).add (p.mul B),fun x => ((u x).and (v x)).mono
      (fun _ t => t.1.mul t.2)⟩
  | exp p z a =>
    obtain ⟨g,A,u⟩ := a
    exact ⟨_,(p.exp z).mul A,fun x => (u x).mono (fun _ t => t.exp)⟩

theorem Family.iterated (p : Family f) (n : ℕ) :
    Poly (fun x => iteratedDeriv n (fun t => f t x) 0) := by
  induction n generalizing f with
  | zero => simpa using p.base
  | succ n ih =>
    obtain ⟨g,A,u⟩ := p.differentiated
    have e : (fun x => iteratedDeriv (n+1) (fun t => f t x) 0) =
        (fun x => iteratedDeriv n (fun t => g t x) 0) := by
      funext x
      rw [iteratedDeriv_succ']
      exact (show deriv (fun t => f t x) =ᶠ[𝓝 0] (fun t => g t x) from
        (u x).mono fun _ h => h.deriv).iteratedDeriv_eq n
    rw [e]
    exact ih A

lemma Family.sum {J : Type} (s : Finset J) (F : J → ℝ → Fn I) (p : ∀ j, Family (F j)) :
    Family (fun t x => ∑ j ∈ s, F j t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .scalar analyticAt_const
  | insert i s h ih => simp only [sum_insert h];exact (p i).add ih

#print axioms Family.iterated
end PriorCheck.TraceGram