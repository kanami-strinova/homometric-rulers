import Mathlib.Data.Real.Basic
import Projection
open Finset
noncomputable section
namespace SRGAudit.Avoidance
variable {E Ω : Type} [DecidableEq E] [DecidableEq Ω]
def good (U : Finset Ω) (B : E → Finset Ω) (S : Finset E) :=
  U.filter fun w => ∀ i ∈ S, w ∉ B i

def mass (S : Finset Ω) : ℝ := S.card

omit [DecidableEq Ω] in
lemma nn (S : Finset Ω) : 0 ≤ mass S := by unfold mass; positivity

omit [DecidableEq Ω] in
lemma mono {X Y : Finset Ω} (h : X ⊆ Y) : mass X ≤ mass Y :=
  Nat.cast_le.mpr (card_le_card h)

lemma union_bound (U : Finset Ω) (B : E → Finset Ω) (T D : Finset E) :
    mass (good U B T) ≤ mass (good U B (T ∪ D)) +
      ∑ j ∈ D, mass (good U B T ∩ B j) := by
  let A := good U B T
  let C := good U B (T ∪ D)
  have h : A ⊆ C ∪ D.biUnion (fun j => A ∩ B j) := by
    intro w hw
    by_cases e : w ∈ C
    · exact mem_union_left _ e
    · apply mem_union_right
      have a := mem_filter.mp hw
      have ex : ∃ j ∈ D, w ∈ B j := by
        by_contra hx
        apply e
        refine mem_filter.mpr ⟨a.1, ?_⟩
        intro j hj
        rcases mem_union.mp hj with h1|h2
        · exact a.2 j h1
        · exact fun z => hx ⟨j,h2,z⟩
      obtain ⟨i,hi,hw'⟩ := ex
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hw,hw'⟩⟩
  have aux : A.card ≤ C.card + ∑ j ∈ D, (A ∩ B j).card :=
    (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  unfold mass
  norm_cast

/-- The 'far' inequality is a finite cardinality version of independence;
    it is only needed for rows disjoint from the event being exposed.
    N contains the event itself. The closed budget is 4 * sum p ≤ 1. -/
structure Setup (U : Finset Ω) (B : E → Finset Ω) (N : E → Finset E) (p : E → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  self : ∀ i, i ∈ N i
  cost : ∀ i, 4 * ∑ j ∈ N i, p j ≤ 1
  far : ∀ i (S : Finset E), (∀ j ∈ S, j ∉ N i) →
    mass (good U B S ∩ B i) ≤ p i * mass (good U B S)

variable {U : Finset Ω} {B : E → Finset Ω} {N : E → Finset E} {p : E → ℝ}
theorem conditional (h : Setup U B N p) (S : Finset E) (i : E) (hi : i ∉ S) :
    mass (good U B S ∩ B i) ≤ 2 * p i * mass (good U B S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let T := S \ N i
    let D := S ∩ N i
    have hT : T ⊆ S := sdiff_subset
    have hD : D ⊆ N i := inter_subset_right
    have hu : T ∪ D = S := by ext j; simp [T,D]; tauto
    have base := h.far i T (fun _ hj => (mem_sdiff.mp hj).2)
    have sub : good U B S ∩ B i ⊆ good U B T ∩ B i := by
      intro w hw
      obtain ⟨a,b⟩ := mem_inter.mp hw
      obtain ⟨c,d⟩ := mem_filter.mp a
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨c,fun j hj => d j (hT hj)⟩,b⟩
    have ht : mass (good U B T) ≤ 2 * mass (good U B S) := by
      by_cases eq : T = S
      · rw [eq]; linarith [nn (good U B S)]
      have ss : T ⊂ S := by
        exact ⟨hT,fun hs => eq (Subset.antisymm hT hs)⟩
      have hb := union_bound U B T D
      rw [hu] at hb
      have est : (∑ j ∈ D, mass (good U B T ∩ B j)) ≤
          ∑ j ∈ D, 2 * p j * mass (good U B T) := by
        refine sum_le_sum ?_
        intro j hj
        exact ih T ss j (fun c => (mem_sdiff.mp c).2 (hD hj))
      rw [← sum_mul, ← mul_sum] at est
      have small := sum_le_sum_of_subset_of_nonneg hD (fun j _ _ => h.pos j)
      have sm : 4 * ∑ j ∈ D, p j ≤ 1 := by linarith [h.cost i]
      have aux := mul_le_mul_of_nonneg_right sm (nn (good U B T))
      linarith
    have b := mul_le_mul_of_nonneg_left ht (h.pos i)
    exact (mono sub).trans (base.trans (b.trans (by apply le_of_eq; ring)))

theorem avoid (h : Setup U B N p) (hu : U.Nonempty) (S : Finset E) :
    (good U B S).Nonempty := by
  induction S using Finset.induction_on with
  | empty => simpa [good] using hu
  | @insert i S hi ih =>
    have e := conditional h S i hi
    have h0 : 0 < mass (good U B S) := Nat.cast_pos.mpr (card_pos.mpr ih)
    have sp := single_le_sum (f := p) (s := N i) (fun j _ => h.pos j) (h.self i)
    have small : 4 * p i ≤ 1 := by linarith [h.cost i]
    have lim := mul_le_mul_of_nonneg_right small h0.le
    have hb := union_bound U B S {i}
    have he : S ∪ {i} = insert i S := by ext w; simp [or_comm]
    rw [he, sum_singleton] at hb
    have hh : 0 < mass (good U B (insert i S)) := by linarith
    exact card_pos.mp (Nat.cast_pos.mp hh)
end SRGAudit.Avoidance
