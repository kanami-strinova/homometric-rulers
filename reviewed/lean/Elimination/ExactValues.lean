import SliceSound
import LabelData
import ThreeConnected
open Finset
namespace Chol.Packed
open Cert Bellman Pareto
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

lemma initial : label ee 19 ∅ = 0 ∧ label ff 19 ∅ = 0 ∧ label ss 19 ∅ = 0 := by
  have h : mask ∅ = 0 := by simp [mask]
  unfold label
  rw [h]
  decide +kernel

lemma terminal :
    label ee 19 (range 25) = 104 ∧ label ff 19 (range 25) = 742 ∧
      label ss 19 (range 25) = 2527 := by
  have h : mask (range 25) = 33554431 := by have := mask_range 25; omega
  unfold label
  rw [h]
  decide +kernel

theorem certified (h : passed graph 19 25 ee ff ss) : Base (edge graph) (range 25) := by
  obtain ⟨e,f,s⟩ := all_bounds symmetry (by decide) h initial
  exact base_of_labels e f s terminal.1 terminal.2.1 terminal.2.2

def Fills (z : List Nat) := cost edges z - 47
def Feasible (z : List Nat) := Play (edge graph) (range 25) z

/-- Minimum fill, best work among minimum-fill plays, and global minimum work.
    The inequality is sharp, since both boundary pairs are attained. -/
theorem extrema (h : Base (edge graph) (range 25)) :
    IsLeast {e | ∃ z, Feasible z ∧ Fills z = e} 57 ∧
    IsLeast {f | ∃ z, Feasible z ∧ Fills z = 57 ∧ cost flops z = f} 759 ∧
    IsLeast {f | ∃ z, Feasible z ∧ cost flops z = f} 742 ∧
    IsLeast {e | ∃ z, Feasible z ∧ cost flops z = 742 ∧ Fills z = e} 58 := by
  obtain ⟨lo,⟨a,ha,ea,fa⟩,⟨c,hc,ec,fc⟩⟩ := h
  have za : Fills a = 57 := by rw [Fills,ea]
  have zc : Fills c = 58 := by rw [Fills,ec]
  refine ⟨⟨⟨a,ha,za⟩,?_⟩,⟨⟨a,ha,za,fa⟩,?_⟩,⟨⟨c,hc,fc⟩,?_⟩,⟨⟨c,hc,fc,zc⟩,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    have := lo z hz
    unfold Fills
    omega
  · rintro _ ⟨z,hz,hf,rfl⟩
    have := lo z hz
    unfold Fills at hf
    omega
  · rintro _ ⟨z,hz,rfl⟩
    exact (lo z hz).2.1
  · rintro _ ⟨z,hz,hf,rfl⟩
    have := lo z hz
    unfold Fills
    omega

lemma extend {P : Nat → Prop} {k : Nat} (h : P k) (p : ∀ z < k, P z) : ∀ z < k+1, P z := by
  intro z hz
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl|lt
  · exact h
  · exact p _ lt

#print axioms initial
#print axioms terminal
#print axioms certified
#print axioms extrema
end Chol.Packed