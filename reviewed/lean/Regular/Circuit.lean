import Binary
open Finset
noncomputable section
namespace SRGAudit
open Bit
variable {J : Type} [Fintype J] [DecidableEq J]
def label (i : Option J) (x : J) : Bit :=
  match i with
  | none => o
  | some j => if x = j then o else z

omit [Fintype J] in
lemma unit_sum (S : Finset (Option J)) (x : J) :
    ∑ i ∈ S, label i x =
     (if none ∈ S then o else z) + (if some x ∈ S then o else z) := by
  have eq (i : Option J) :
       label i x = (if i = none then o else 0) + (if i = some x then o else 0) := by
    cases i with
    | none => simp [label]
    | some j =>
      by_cases e : j=x
      · subst j; simp [label]
      · simp [label,e,Ne.symm e];rfl
  simp only [eq, sum_add_distrib, sum_ite_eq']
  rfl

theorem circuit (S : Finset (Option J)) :
    (∀ x, (∑ i ∈ S, label i x) = 0) ↔ S = ∅ ∨ S = univ := by
  constructor
  · intro h
    by_cases hn : none ∈ S
    · right
      ext i
      rw [iff_true_intro (mem_univ i),iff_true]
      cases i with
      | none => exact hn
      | some j =>
        by_contra hm
        have e := h j
        rw [unit_sum,if_pos hn,if_neg hm] at e
        exact (by decide : ¬ o + z = (0:Bit)) e
    · left
      ext i
      rw [iff_false_intro (Finset.not_mem_empty i), iff_false]
      intro hi
      cases i with
      | none => exact hn hi
      | some j =>
        have e := h j
        rw [unit_sum,if_neg hn,if_pos hi] at e
        exact (by decide : ¬ z + o = (0:Bit)) e
  · rintro (rfl|rfl) x
    · simp
    · rw [unit_sum,if_pos (mem_univ _),if_pos (mem_univ _)];rfl

omit [Fintype J] in
theorem label_distinct (hJ : ∀ i : J, ∃ j, j ≠ i) :
    Function.Injective (@label J _) := by
  intro u v e
  cases u <;> cases v
  · rfl
  · rename_i i
    obtain ⟨j,hj⟩ := hJ i
    have h := congrFun e j
    simp [label,hj] at h
  · rename_i i
    obtain ⟨j,hj⟩ := hJ i
    have h := congrFun e j
    simp [label,hj] at h
  · rename_i i j
    by_cases eq : i=j
    · rw [eq]
    · have h := congrFun e i
      simp [label,eq] at h

end SRGAudit
