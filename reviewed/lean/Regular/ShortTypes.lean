import MainProfile
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

def Allowed (r : ℕ) (A : Pattern n) :=
  Simple A ∧ ∀ x, 3 ≤ (neigh A x).card ∧ r < (univ.filter (reach A x)).card
def kinds (r n : ℕ) : Finset (Finset (Pattern n)) :=
  ((univ.image (@graphOf n)).filter (Allowed r)).image copiesOf
theorem orbit_member {A : Pattern n} (h : Allowed r A) : copiesOf A ∈ kinds r n := by
  obtain ⟨b,e⟩ := can_encode h.1
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_univ _,e⟩,h⟩,rfl⟩

lemma has_model (i : ↥(kinds r n)) : ∃ A, Allowed r A ∧ copiesOf A = i.val := by
  obtain ⟨A,h,e⟩ := mem_image.mp i.property
  exact ⟨A,(mem_filter.mp h).2,e⟩
def model (i : ↥(kinds r n)) := (has_model i).choose
theorem model_allowed (i : ↥(kinds r n)) : Allowed r (model i) := (has_model i).choose_spec.1
theorem model_eq (i : ↥(kinds r n)) : copiesOf (model i) = i.val := (has_model i).choose_spec.2
abbrev Index (r k : ℕ) := Σ n : Fin k, ↥(kinds r (n.val+1))
def orderOf (i : Index r k) := i.1.val+1
def graph (i : Index r k) : Pattern (orderOf i) := model i.2
theorem good (i : Index r k) : Allowed r (graph i) := model_allowed i.2
theorem weight_le (i : Index r k) : orderOf i ≤ k := i.1.isLt
theorem positive (i : Index r k) : 0 < orderOf i := Nat.succ_pos _
#print axioms orbit_member
end SRGAudit.Plant.Short
