import Blocks0
import Blocks1
import Blocks2
import Blocks3
import Blocks4
import Blocks5
import Blocks6
import Blocks7
import ExactRatio
open Finset
namespace Chol.Packed
open Cert Bellman Pareto
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem checked25 : passed graph 19 25 ee ff ss := by
  change ∀ z < 64, block graph 19 z 25 ee ff ss = true
  refine extend chunk63 ?_
  refine extend chunk62 ?_
  refine extend chunk61 ?_
  refine extend chunk60 ?_
  refine extend chunk59 ?_
  refine extend chunk58 ?_
  refine extend chunk57 ?_
  refine extend chunk56 ?_
  refine extend chunk55 ?_
  refine extend chunk54 ?_
  refine extend chunk53 ?_
  refine extend chunk52 ?_
  refine extend chunk51 ?_
  refine extend chunk50 ?_
  refine extend chunk49 ?_
  refine extend chunk48 ?_
  refine extend chunk47 ?_
  refine extend chunk46 ?_
  refine extend chunk45 ?_
  refine extend chunk44 ?_
  refine extend chunk43 ?_
  refine extend chunk42 ?_
  refine extend chunk41 ?_
  refine extend chunk40 ?_
  refine extend chunk39 ?_
  refine extend chunk38 ?_
  refine extend chunk37 ?_
  refine extend chunk36 ?_
  refine extend chunk35 ?_
  refine extend chunk34 ?_
  refine extend chunk33 ?_
  refine extend chunk32 ?_
  refine extend chunk31 ?_
  refine extend chunk30 ?_
  refine extend chunk29 ?_
  refine extend chunk28 ?_
  refine extend chunk27 ?_
  refine extend chunk26 ?_
  refine extend chunk25 ?_
  refine extend chunk24 ?_
  refine extend chunk23 ?_
  refine extend chunk22 ?_
  refine extend chunk21 ?_
  refine extend chunk20 ?_
  refine extend chunk19 ?_
  refine extend chunk18 ?_
  refine extend chunk17 ?_
  refine extend chunk16 ?_
  refine extend chunk15 ?_
  refine extend chunk14 ?_
  refine extend chunk13 ?_
  refine extend chunk12 ?_
  refine extend chunk11 ?_
  refine extend chunk10 ?_
  refine extend chunk9 ?_
  refine extend chunk8 ?_
  refine extend chunk7 ?_
  refine extend chunk6 ?_
  refine extend chunk5 ?_
  refine extend chunk4 ?_
  refine extend chunk3 ?_
  refine extend chunk2 ?_
  refine extend chunk1 ?_
  refine extend chunk0 ?_
  intro z hz
  exact (Nat.not_lt_zero z hz).elim

theorem base25 : Base (edge graph) (range 25) := certified checked25

theorem values25 :
    value25 edges = 104 ∧ value25 flops = 742 ∧ value25 score = 2527 :=
  block_iff.mp base25

theorem frontier25 : Frontier (edge graph) (range 25) 1 := Pareto.base base25

theorem exact_minima :
    IsLeast {e | ∃ z, Feasible z ∧ Fills z = e} 57 ∧
    IsLeast {f | ∃ z, Feasible z ∧ Fills z = 57 ∧ cost flops z = f} 759 ∧
    IsLeast {f | ∃ z, Feasible z ∧ cost flops z = f} 742 ∧
    IsLeast {e | ∃ z, Feasible z ∧ cost flops z = 742 ∧ Fills z = e} 58 :=
  extrema base25

/-- A concrete three-connected maximum-degree-four instance. No assumptions
    on candidate labels, elimination order or an external computation. -/
theorem conflict25 :
    Sym (edge graph) ∧ KConn (edge graph) (range 25) 3 ∧
    (∀ i ∈ range 25, ¬edge graph i i ∧ (nb (edge graph) (range 25) i).card ≤ 4) ∧
    (nb (edge graph) (range 25) 3).card = 4 ∧
    (∑ i ∈ range 25, (nb (edge graph) (range 25) i).card) = 2 * 47 ∧
    (∃ z, BestAmongMinFill z) ∧ (∃ z, BestWork z) ∧
    ∀ u v, BestAmongMinFill u → BestWork v →
      Fills u = 57 ∧ cost flops u = 759 ∧ Fills v ≥ 58 ∧ cost flops v = 742 ∧
      (cost flops u : ℚ) / (cost flops v : ℚ) = 759 / 742 ∧
      (1 : ℚ) < (cost flops u : ℚ) / (cost flops v : ℚ) :=
  ⟨symmetry,connected,parameters.2.1,parameters.2.2.1,parameters.2.2.2,ratio_of_base base25⟩

#print axioms checked25
#print axioms base25
#print axioms values25
#print axioms frontier25
#print axioms exact_minima
#print axioms conflict25
end Chol.Packed