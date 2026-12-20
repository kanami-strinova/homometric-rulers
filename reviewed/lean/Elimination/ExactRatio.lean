import ExactValues
import Universal
open Finset
namespace Chol.Packed
open Cert Bellman Pareto

def MinFill (z : List Nat) : Prop := Feasible z ∧ ∀ w, Feasible w → Fills z ≤ Fills w
def BestAmongMinFill (z : List Nat) : Prop :=
  MinFill z ∧ ∀ w, MinFill w → cost flops z ≤ cost flops w
def BestWork (z : List Nat) : Prop := Feasible z ∧ ∀ w, Feasible w → cost flops z ≤ cost flops w

theorem ratio_of_base (h : Base (edge graph) (range 25)) :
    (∃ z, BestAmongMinFill z) ∧ (∃ z, BestWork z) ∧
    ∀ u v, BestAmongMinFill u → BestWork v →
      Fills u = 57 ∧ cost flops u = 759 ∧ Fills v ≥ 58 ∧ cost flops v = 742 ∧
      (cost flops u : ℚ) / (cost flops v : ℚ) = 759 / 742 ∧
      (1 : ℚ) < (cost flops u : ℚ) / (cost flops v : ℚ) := by
  obtain ⟨lo,⟨a,ha,ea,fa⟩,⟨c,hc,ec,fc⟩⟩ := h
  have ma : MinFill a := by
    refine ⟨ha,fun w hw => ?_⟩
    have := lo w hw
    unfold Fills
    omega
  have best : BestAmongMinFill a := by
    refine ⟨ma,fun w hw => ?_⟩
    have h := hw.2 a ha
    have := lo w hw.1
    unfold Fills at h
    omega
  have work : BestWork c := ⟨hc,fun w hw => fc.le.trans (lo w hw).2.1⟩
  refine ⟨⟨a,best⟩,⟨c,work⟩,?_⟩
  intro u v hu hv
  have eq : cost flops u = 759 := (le_antisymm (hu.2 a ma) (best.2 u hu.1)).trans fa
  have ev : cost flops v = 742 := (le_antisymm (hv.2 c hc) (work.2 v hv.1)).trans fc
  have eu := hu.1.2 a ha
  have iu := lo u hu.1.1
  have iv := lo v hv.1
  unfold Fills at eu ⊢
  rw [eq,ev]
  refine ⟨by omega,rfl,by omega,rfl,?_,?_⟩ <;> norm_num

#print axioms ratio_of_base
end Chol.Packed