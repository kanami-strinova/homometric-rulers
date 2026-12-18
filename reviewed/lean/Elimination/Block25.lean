import ReplayBlock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
namespace Chol.Cert
open Pareto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def masks : List ℕ :=
  [16777288,4719616,4227328,4227585,524864,328192,401,8945728,1114180,2097208,
   2164738,136192,25298944,26476544,4423680,16524,17696,2119680,9445408,16777362,
   2367744,1181184,16398,274560,536577]
def graph : Rows := data masks
def A : List ℕ := [21,14,13,12,17,7,5,18,4,2,8,1,19,23,20,16,10,22,15,9,24,6,3]
def B : List ℕ := [22,18,16,15,13,20,17,12,21,5,23,10,4,19,2,14,9,8,7,1,24,6,3]
def u : List ℕ := [3,3,4,4,4,4,8,4,3,5,3,3,5,3,7,8,7,6,5,5,4,3,2,1,0]
def v : List ℕ := [3,3,4,4,4,4,4,5,4,5,7,6,6,6,3,5,5,6,6,5,4,3,2,1,0]

lemma symmetry : Sym (edge graph) := sym (l := masks) (by decide +kernel)
lemma validA : Ordered 25 (0::11::A) := by unfold Ordered; decide +kernel
lemma calcA : trace graph (0::11::A) = u := by decide +kernel
lemma calcB : trace graph (0::11::B) = v := by decide +kernel

lemma validB : Ordered 25 (0::11::B) := by unfold Ordered; decide +kernel
lemma validAr : Ordered 25 (11::0::A) := by unfold Ordered; decide +kernel
lemma validBr : Ordered 25 (11::0::B) := by unfold Ordered; decide +kernel
lemma calcAr : trace graph (11::0::A) = u := by decide +kernel
lemma calcBr : trace graph (11::0::B) = v := by decide +kernel

def degrees (g : Rows) (n i : ℕ) :=
  ((List.range n).filter (fun j => j != i && (g i).testBit j)).length

lemma degrees_ok (g : Rows) (n i : ℕ) :
    (nb (edge g) (range n) i).card = degrees g n i := by
  let p := fun j => j != i && (g i).testBit j
  have h : nb (edge g) (range n) i = ((List.range n).filter p).toFinset := by
    ext j
    simp [edge,p,and_left_comm,and_assoc,and_comm]
  exact (congrArg Finset.card h).trans
    (List.toFinset_card_of_nodup (List.nodup_range.filter p))

lemma degree_sum (g : Rows) (n : ℕ) :
    (∑ i ∈ range n, (nb (edge g) (range n) i).card) =
    ((List.range n).map (degrees g n)).sum := by
  simp only [degrees_ok]
  rw [← List.sum_toFinset _ List.nodup_range]
  have h : (List.range n).toFinset = range n := by ext; simp
  rw [h]

/-- The literal block from graphs.txt has no loops, has maximum degree four,
    and the sum of degrees is 94 (47 original edges). -/
theorem parameters :
    Sym (edge graph) ∧
    (∀ i ∈ range 25, ¬edge graph i i ∧ (nb (edge graph) (range 25) i).card ≤ 4) ∧
    (nb (edge graph) (range 25) 3).card = 4 ∧
    (∑ i ∈ range 25, (nb (edge graph) (range 25) i).card) = 2 * 47 := by
  refine ⟨symmetry,?_,?_,?_⟩
  · have h : (List.range 25).all (fun i => !(graph i).testBit i && decide (degrees graph 25 i ≤ 4)) =
        true := by decide +kernel
    intro i hi
    rw [degrees_ok]
    simpa [edge] using List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp hi))
  · rw [degrees_ok]
    decide +kernel
  · rw [degree_sum]
    decide +kernel

def Supports (x : ℕ) (z : List ℕ) :=
  ∃ P, Port (edge graph) P ((range 25).erase x) (nb (edge graph) (range 25) x) x z

theorem witnesses :
    Play (edge graph) (range 25) u ∧ cost edges u = 104 ∧ cost flops u = 759 ∧
    Play (edge graph) (range 25) v ∧ cost edges v = 105 ∧ cost flops v = 742 ∧
    Supports 0 u ∧ Supports 0 v ∧ Supports 11 u ∧ Supports 11 v := by
  have a := port symmetry validA
  have b := port symmetry validB
  have ar := port symmetry validAr
  have br := port symmetry validBr
  rw [calcA] at a
  rw [calcB] at b
  rw [calcAr] at ar
  rw [calcBr] at br
  exact ⟨a.1, by decide +kernel, by decide +kernel, b.1, by decide +kernel, by decide +kernel,
    a.2, b.2, ar.2, br.2⟩

theorem port_certificates (x : ℕ) (h : x = 0 ∨ x = 11) :
    Ports (edge graph) ((range 25).erase x) (nb (edge graph) (range 25) x) x 1 := by
  obtain ⟨_,eu,fu,_,ev,fv,ou,ov,iu,iv⟩ := witnesses
  have hp : Supports x u ∧ Supports x v := by
    rcases h with rfl|rfl
    · exact ⟨ou,ov⟩
    · exact ⟨iu,iv⟩
  intro t ht
  rcases Nat.eq_zero_or_pos t with h0|h1
  · obtain ⟨P,hP⟩ := hp.1
    exact ⟨P,u,hP,by unfold Point; omega⟩
  obtain ⟨P,hP⟩ := hp.2
  exact ⟨P,v,hP,by unfold Point; omega⟩

/-- The only remaining condition in the single-block frontier is the
    lower bound over all possible orders. -/
theorem single_block (lo : ∀ z, Play (edge graph) (range 25) z →
    104 ≤ cost edges z ∧ 742 ≤ cost flops z ∧ (cost edges z = 104 → 759 ≤ cost flops z)) :
    Frontier (edge graph) (range 25) 1 := by
  obtain ⟨hu,eu,fu,hv,ev,fv,_⟩ := witnesses
  exact Pareto.base ⟨lo,⟨_,hu,eu,fu⟩,⟨_,hv,ev,fv⟩⟩

#print axioms parameters
#print axioms witnesses
#print axioms port_certificates
#print axioms single_block
end Chol.Cert
