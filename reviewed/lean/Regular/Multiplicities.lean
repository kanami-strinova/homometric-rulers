import CoreTypes
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {n : ℕ}

/-- Multiplicities equal the absolute values of the requested coordinates. -/
abbrev Tokens (f : Pattern n → ℤ) := Σ i : ↥(types n), Fin (f (rep i)).natAbs
def pattern (f : Pattern n → ℤ) (s : Tokens f) := rep s.1
def selected (f : Pattern n → ℤ) (test : ℤ → Prop) : List (Tokens f) :=
  (univ.filter fun s : Tokens f => test (f (rep s.1))).toList

theorem selected_nodup (f : Pattern n → ℤ) (test : ℤ → Prop) :
    (selected f test).Nodup := nodup_toList _

theorem table (f : Pattern n → ℤ) (test : ℤ → Prop) (A : Pattern n) :
    isoBalance A (pattern f) (selected f test) =
      ∑ i : ↥(types n), if test (f (rep i)) ∧ (isos A (rep i)).Nonempty
        then ((f (rep i)).natAbs:ℤ) else 0 := by
  unfold isoBalance selected
  rw [sum_map_toList,sum_filter,Fintype.sum_sigma]
  refine sum_congr rfl ?_
  intro i _
  by_cases ht : test (f (rep i)) <;> by_cases hi : (isos A (rep i)).Nonempty <;>
    simp [pattern,ht,hi]

theorem signed_table (f : Pattern n → ℤ) (A : Pattern n) :
    isoBalance A (pattern f) (selected f (fun z => 0 ≤ z)) -
    isoBalance A (pattern f) (selected f (fun z => z < 0)) =
      ∑ i : ↥(types n), if (isos A (rep i)).Nonempty then f (rep i) else 0 := by
  rw [table,table,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : (isos A (rep i)).Nonempty
  · by_cases hz : 0 ≤ f (rep i)
    · simp [hi,hz,not_lt.mpr hz,Int.natAbs_of_nonneg hz]
    · simp [hi,hz,lt_of_not_ge hz,abs_of_neg (lt_of_not_ge hz)]
  · simp [hi]

theorem multiplicities (f : Pattern n → ℤ)
    (orbit : ∀ A B, copiesOf A = copiesOf B → f A = f B)
    (vanish : ∀ A, Simple A → ¬ Core A → f A = 0)
    (A : Pattern n) (h : Simple A) :
    f A = isoBalance A (pattern f) (selected f (fun z => 0 ≤ z)) -
    isoBalance A (pattern f) (selected f (fun z => z < 0)) := by
  rw [signed_table]
  have hit (i : ↥(types n)) : (isos A (rep i)).Nonempty ↔ copiesOf A = i.val := by
    rw [orbit_eq h (rep_core i).simple,rep_eq]
  by_cases hz : f A = 0
  · rw [hz]
    symm;apply sum_eq_zero
    intro i _
    split
    · next hi => exact (orbit A _ ((orbit_eq h (rep_core i).simple).mp hi)).symm.trans hz
    · rfl
  have c : Core A := by by_contra no;exact hz (vanish A h no)
  let i : ↥(types n) := ⟨copiesOf A,orbit_in c⟩
  rw [sum_eq_single i]
  · have e := (hit i).mpr rfl
    rw [if_pos e]
    exact orbit A _ ((orbit_eq h (rep_core i).simple).mp e)
  · intro j _ ne
    exact if_neg (fun p => ne (Subtype.ext ((hit j).mp p).symm))
  · simp

variable {J : Type} [Fintype J]
def fourier (G : J → SignGraph n) (v : J → ℤ) (A : Pattern n) :=
  ∑ j, v j * kernel upper A (G j)

lemma orbit_fourier (G : J → SignGraph n) (v : J → ℤ) (A B : Pattern n)
    (eq : copiesOf A = copiesOf B) : fourier G v A = fourier G v B := by
  simp only [fourier,kernel,eq]

/-- The realization direction of the first theorem.  The input consists only
    of the canonical sign types, their integer weights and the vanishing tests.
    All planted copies, switching indices and signs are constructed internally. -/
theorem realize [Nonempty (Fin n)]
    (G : J → SignGraph n) (sg : ∀ j, SignMatrix (G j))
    (kg : ∀ j, key (Fin n) (G j) univ = G j) (v : J → ℤ)
    (vanish : ∀ A, Simple A → ¬ Core A → fourier G v A = 0) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ W W' : Points m → Points m → ℤ, regular W ∧ regular W' ∧
      (∀ k < n, ∀ F : SignGraph k, countType W F = countType W' F) ∧
      ∀ F : SignGraph n, (countType W F : ℤ) - countType W' F =
        2 * ((2:ℤ)^m)^n * ∑ j, if G j = F then v j else 0 := by
  let f := fourier G v
  refine ⟨threshold (Fintype.card (Tokens f)*n) n,?_⟩
  intro m hm
  refine canonical_direction (pattern f) (fun s => rep_core s.1) hm
    (selected f (fun z => z < 0)) (selected f (fun z => 0 ≤ z))
    (selected_nodup _ _) (selected_nodup _ _) G sg kg v ?_
  intro A sym loop small
  exact multiplicities f (orbit_fourier G v) vanish A ⟨sym,loop,small⟩

#print axioms table
#print axioms signed_table
#print axioms multiplicities
#print axioms realize
end SRGAudit.Plant
