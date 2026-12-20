import GramBase
open Matrix Filter Finset
open scoped Topology
noncomputable section
namespace PriorCheck.Gram
open Wish
variable {I : Type} [Fintype I] [DecidableEq I]

lemma iterated_shift (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv (n+1) (fun z => z * f z) 0 =
      (↑(n+1 : ℕ) : ℂ) * iteratedDeriv n f 0 := by
  have eq (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : deriv (fun z => z * f z) =ᶠ[𝓝 0] f + (fun z => z * deriv f z) := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    simpa only [Pi.add_apply,one_mul] using
      ((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).deriv
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_succ',(eq f hf).iteratedDeriv_eq 0]
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ',(eq f hf).iteratedDeriv_eq (n+1),
      iteratedDeriv_add hf.contDiffAt
      (show AnalyticAt ℂ (fun z => z * deriv f z) 0 from analyticAt_id.mul hf.deriv).contDiffAt,
      ih hf.deriv,iteratedDeriv_succ']
    push_cast
    ring

#print axioms iterated_shift
end PriorCheck.Gram