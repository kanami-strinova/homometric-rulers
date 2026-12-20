import ShapeGen
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I K D : Type} [Fintype I] [Fintype K] [Fintype D] [LinearOrder D]
variable (part : I → K) (rank : I → ℕ)

def ordered (f : I → D) : Prop :=
  ∀ i j, part i = part j → rank i ≤ rank j → f i ≤ f j

def bag (f : I → D) (p : K × D) : Fin (Fintype.card I + 1) :=
  ⟨(univ.filter (fun i => (part i,f i) = p)).card, Nat.lt_succ_of_le (card_le_univ _)⟩

omit [Fintype K] in
lemma below (f : I → D) (k : K) (d : D) :
    (univ.filter (fun i => part i = k ∧ f i ≤ d)).card =
      ∑ a ∈ univ.filter (fun a => a ≤ d), (bag part f (k,a)).val := by
  let S := univ.filter (fun i => part i = k ∧ f i ≤ d)
  change S.card = _
  have t : ∀ i ∈ S, f i ∈ univ.filter (fun a => a ≤ d) := by
    intro i h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  rw [card_eq_sum_ones,←sum_fiberwise_of_maps_to t (fun _ => 1)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  change _ = (univ.filter (fun i => (part i,f i) = (k,a))).card
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext i
  have e := (mem_filter.mp ha).2
  simp only [S,mem_filter,mem_univ,true_and,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ e⟩,h.2⟩⟩

omit [Fintype K] in
lemma recover_le {f g : I → D} (hf : ordered part rank f) (hg : ordered part rank g)
    (eq : bag part f = bag part g) (i : I) : f i ≤ g i := by
  by_contra! bad
  let A := univ.filter (fun j => part j = part i ∧ f j ≤ g i)
  let B := univ.filter (fun j => part j = part i ∧ g j ≤ g i)
  have t : A ⊂ B := by
    refine ⟨?_,fun sub => ?_⟩
    · intro j hj
      obtain ⟨all,same,le⟩ := mem_filter.mp hj
      have r : rank j ≤ rank i := le_of_not_gt fun e =>
        (not_le_of_gt bad) ((hf i j same.symm e.le).trans le)
      exact mem_filter.mpr ⟨all,same,hg j i same r⟩
    · exact (not_le_of_gt bad) (mem_filter.mp (sub
        (show i ∈ B from mem_filter.mpr ⟨mem_univ _,rfl,le_rfl⟩))).2.2
  have e : A.card = B.card := by
    unfold A B;rw [below,below,eq]
  exact (card_lt_card t).ne e

omit [Fintype K] in
lemma recover {f g : I → D} (hf : ordered part rank f) (hg : ordered part rank g)
    (eq : bag part f = bag part g) : f = g :=
  funext fun i => le_antisymm (recover_le _ _ hf hg eq i) (recover_le _ _ hg hf eq.symm i)

theorem weight (f : I → D) (x : D → ℝ) :
    (∏ i, x (f i)) = ∏ p : K × D, x p.2 ^ (bag part f p).val := by
  rw [←prod_fiberwise univ (fun i => (part i,f i)) (fun i => x (f i))]
  refine prod_congr rfl fun p _ => ?_
  unfold bag
  rw [←prod_const]
  exact prod_congr rfl fun i hi => congrArg x (congrArg Prod.snd (mem_filter.mp hi).2)

#print axioms recover
#print axioms weight
end PriorCheck.Shape
