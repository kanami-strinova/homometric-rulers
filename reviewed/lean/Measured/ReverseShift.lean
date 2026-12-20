import WickLinear
import TensorPull
import FilterEnergy
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s : ℝ} {U : J → I → ℝ}
set_option maxHeartbeats 900000

lemma jet_contract (hu : ContractiveRows U) (hs : 0 < s)
    (Q : (J → ℝ) → K → ℝ) (q : ∀ i, Poly (fun y => Q y i)) (x : I → ℝ) (j : ℕ) :
    jetEnergy (fun z => Q (applyU U z)) x s j ≤ jetEnergy Q (applyU U x) s j := by
  unfold jetEnergy
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  let A (a : Word J j) :=
    along (List.ofFn a) (fun h => Q (applyU U x+h) i) 0 / j.factorial
  have e (w : Word I j) :
      along (List.ofFn w) (fun h => Q (applyU U (x+h)) i) 0 / j.factorial =
        pullTensor U A w := jet_applyU U (q i) x w
  simp only [e]
  exact pull_bound hu A

/-- The real Gaussian shift part of reverse replacement. The statistic
    depends on the filtered polynomial and input map but not the centre,
    loss target, radius or correction sequence. The hypotheses on Q still
    need to be obtained from the covariance experiment. -/
theorem reverse_shift (hu : ContractiveRows U) (hs : 0 < s)
    (Q : (J → ℝ) → K → ℝ) (q : ∀ i, Poly (fun y => Q y i)) :
    ∃ T : (I → ℝ) → K → ℝ, Measurable T ∧ (∀ i, Poly (fun z => T z i)) ∧
      ∀ x, (∀ i, (∫ g, T (obs x s g) i ∂law I) = Q (applyU U x) i) ∧
      ∀ (v : K → ℝ) (R : ℝ) (e : ℕ → ℝ), 0 ≤ R → (∀ j, 0 ≤ e j) →
        Summable e → (∑' j, e j) ≤ R →
        (∑ i, (Q (applyU U x) i - v i)^2) ≤ 4*R^2 →
        (∀ j : ℕ, jetEnergy Q (applyU U x) s (j+1) ≤
          2*(R^2*(1/2:ℝ)^(j+1)) + 2*(e j)^2) →
        Integrable (fun g => ∑ i, (T (obs x s g) i-v i)^2) (law I) ∧
        (∫ g, ∑ i, (T (obs x s g) i-v i)^2 ∂law I) ≤ 8*R^2 := by
  let P := fun z => Q (applyU U z)
  obtain ⟨T,m,p,h⟩ := inverse_exact_risk hs P (fun i => poly_applyU U (q i))
  refine ⟨T,m,p,fun x => ⟨fun i => ((h x).1 i).2,?_⟩⟩
  intro v R e hr he se be bias deg
  have energy := Branch.filter_energy (E:=fun j => jetEnergy P x s (j+1)) hr
    (fun j => by unfold jetEnergy; positivity) he se be
    (fun j => (jet_contract hu hs Q q x (j+1)).trans (deg j))
  obtain ⟨ok,eq⟩ := (h x).2.2 v
  refine ⟨ok,eq.trans_le ?_⟩
  exact (add_le_add bias energy.2).trans (by linarith)

#print axioms jet_contract
#print axioms reverse_shift
end PriorCheck.Wick