import SmallData
open Finset
namespace Chol.Packed.Small
open Bellman Cert Pareto
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def a := [17,15,13,9,4,12,3,7,16,8,11,10,6,2,14,5,1,0]
def c := [17,15,16,14,12,9,7,6,2,4,13,8,5,11,10,3,1,0]

theorem parameters18 :
    Sym (edge g) ∧
    (∀ i ∈ range 18, ¬edge g i i ∧ (nb (edge g) (range 18) i).card ≤ 4) ∧
    (nb (edge g) (range 18) 17).card = 4 ∧
    (∑ i ∈ range 18, (nb (edge g) (range 18) i).card) = 2 * 33 := by
  refine ⟨sym18,?_,?_,?_⟩
  · have h : (List.range 18).all (fun i => !(g i).testBit i && decide (degrees g 18 i ≤ 4)) =
        true := by decide +kernel
    intro i hi
    rw [degrees_ok]
    simpa [edge] using List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi))
  · rw [degrees_ok]
    decide +kernel
  · rw [degree_sum]
    decide +kernel

theorem conflict18 :
    (∀ z, Play (edge g) (range 18) z → 65 ≤ cost edges z ∧ 428 ≤ cost flops z ∧
       1534 ≤ 17 * cost edges z + cost flops z ∧ (cost edges z = 65 → 429 ≤ cost flops z)) ∧
    (∃ z, Play (edge g) (range 18) z ∧ cost edges z = 65 ∧ cost flops z = 429) ∧
    (∃ z, Play (edge g) (range 18) z ∧ cost edges z = 66 ∧ cost flops z = 428) := by
  have h0 : label smallE 18 ∅ = 0 ∧ label smallF 18 ∅ = 0 ∧ label smallS 18 ∅ = 0 := by
    unfold label
    rw [show mask ∅ = 0 by simp [mask]]
    decide +kernel
  obtain ⟨e,f,s⟩ := all_bounds sym18 (by decide) full18 h0
  have hv : label smallE 18 (range 18) = 65 ∧ label smallF 18 (range 18) = 428 ∧
      label smallS 18 (range 18) = 1534 := by
    unfold label
    rw [show mask (range 18) = 262143 by have := mask_range 18; omega]
    decide +kernel
  have pa : Ordered 18 a := by unfold Ordered; decide +kernel
  have pc : Ordered 18 c := by unfold Ordered; decide +kernel
  refine ⟨?_,⟨_,(port sym18 pa).1,by decide +kernel,by decide +kernel⟩,
    ⟨_,(port sym18 pc).1,by decide +kernel,by decide +kernel⟩⟩
  intro z hz
  have u := lower sym18 e z hz
  have v := lower sym18 f z hz
  have w := lower sym18 s z hz
  rw [score_eq] at w
  omega

#print axioms parameters18
#print axioms conflict18
end Chol.Packed.Small