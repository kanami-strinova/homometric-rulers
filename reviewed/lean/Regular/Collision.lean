import Marginals
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

abbrev Dup (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}
def repeats (f : Fin n → V) := univ.filter (fun p : Dup n => f p.val.1 = f p.val.2)
def choose1 (s : Finset (Dup n)) : Option (Dup n) :=
  if h : s.Nonempty then some h.choose else none

omit [Fintype V] in
lemma reps {f : Fin n → V} : (repeats f).Nonempty ↔ ¬ Function.Injective f := by
  constructor
  · rintro ⟨p,hp⟩ hi
    exact p.property (hi (mem_filter.mp hp).2)
  · intro h
    by_contra e
    apply h
    intro i j he
    by_contra hj
    exact e ⟨⟨(i,j),hj⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩

def part (A : Pattern n) (W : V → V → ℤ) (p : Dup n) (f : Fin n → V) :=
  if choose1 (repeats f) = some p then term A W f else 0
omit [Fintype V] in
lemma parts (A : Pattern n) (W : V → V → ℤ) (f : Fin n → V) :
    term A W f = (if Function.Injective f then term A W f else 0) +
    ∑ p, part A W p f := by
  by_cases hi : Function.Injective f
  · have h : ¬(repeats f).Nonempty := fun t => (reps.mp t) hi
    simp [part,choose1,dif_neg h,hi]
  · have h := reps.mpr hi
    simp [part,choose1,dif_pos h,hi]

lemma reduce_part (A : Pattern n) (W : V → V → ℤ) (p : Dup n) (f : Fin n → V) :
    ∑ x, part A W p (Function.update f p.val.1 x) =
      part A W p (Function.update f p.val.1 (f p.val.2)) := by
  refine sum_eq_single_of_mem _ (mem_univ _) ?_
  intro x _ nx
  unfold part
  apply if_neg
  intro he
  have h : p ∈ repeats (Function.update f p.val.1 x) := by
    unfold choose1 at he
    split at he
    · next h => have t := h.choose_spec; rw [Option.some.inj he] at t; exact t
    · contradiction
  have e := (mem_filter.mp h).2
  exact nx (by simpa [Function.update_of_ne (Ne.symm p.property)] using e)

omit [DecidableEq V] in
lemma switch_sum (i : Fin n) (f : (Fin n → V) → ℤ) :
    (∑ g : Fin n → V, ∑ x : V, f (Function.update g i x)) =
        (Fintype.card V:ℤ) * ∑ g, f g := by
  let swap : (Fin n → V) × V → (Fin n → V) × V :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have inv (p) : swap (swap p) = p := by simp [swap]
  let e : (Fin n → V) × V ≃ (Fin n → V) × V := ⟨swap,swap,inv,inv⟩
  have h := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] using h

end SRGAudit.Plant.Nec
