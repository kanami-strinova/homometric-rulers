import BranchEstimate
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape
variable {b n : ℕ}

lemma ascending_min (s : Finset ℕ) (N : ℕ) :
    (∏ x ∈ range s.card, (N+x)) ≤ ∏ x ∈ s, (N+x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let m := s.max' ne
      have mem : m ∈ s := max'_mem _ _
      have sub : s.erase m ⊆ range m := by
        intro x h
        obtain ⟨nm,hm⟩ := mem_erase.mp h
        exact mem_range.mpr (lt_of_le_of_ne (le_max' s _ hm) nm)
      have le : (s.erase m).card ≤ m := (card_le_card sub).trans_eq (card_range m)
      conv_lhs => rw [←card_erase_add_one mem]
      rw [prod_range_succ,←prod_erase_mul _ _ mem]
      exact Nat.mul_le_mul (ih _ (erase_ssubset mem)) (Nat.add_le_add_left le _)
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

lemma distinct_tags {xi : Fin b → ℕ} (u : Cell xi → ℕ) (n : ℕ)
    (inj : ∀ x y, row xi x = row xi y → u x = u y → x = y) :
    boxesProd xi n ≤ ∏ x, (n + u x) := by
  rw [split_prod,Fintype.prod_sigma]
  apply prod_le_prod (by intros;omega)
  intro i _
  have h : Function.Injective (fun v : Fin (xi i) => u ⟨i,v⟩) := by
    intro v w e
    have eq := inj ⟨i,v⟩ ⟨i,w⟩ rfl e
    simpa using eq
  have lo := ascending_min (univ.image fun v : Fin (xi i) => u ⟨i,v⟩) n
  rw [card_image_of_injective _ h,card_univ,Fintype.card_fin,prod_image h.injOn] at lo
  exact lo

def mark (mu nu : Fin b → ℕ) (n : ℕ) : Cell mu ⊕ Cell nu → ℕ :=
  Sum.elim (fun z => n + col mu z) (col nu)

lemma count_marks (mu nu : Fin b → ℕ) (w : ∀ i, nu i ≤ n/32) :
    (∏ z, (n + mark mu nu n z)) ≤ (2*n)^(area nu) * boxesProd mu (2*n) := by
  rw [Fintype.prod_sum_type,mul_comm]
  apply Nat.mul_le_mul
  · rw [←cell_card,←card_univ,←prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro i _
    change n + i.2.val ≤ _
    have := i.2.isLt
    have := w i.1
    omega
  · unfold boxesProd
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro i _
    change n + (n + col mu i) ≤ _
    omega

theorem column_estimate (xi mu nu : Fin b → ℕ) (w : ∀ i, nu i ≤ n/32)
    (map : Cell xi ≃ Cell mu ⊕ Cell nu)
    (no_double : ∀ x y, row xi x = row xi y →
       mark mu nu n (map x) = mark mu nu n (map y) → x = y) :
    content n (fun z => (row xi z).val) (col xi) ≤
      (2*(n:ℝ))^(area nu) * boxesProd mu (2*n) := by
  refine (upper_content xi n).trans ?_
  have t := distinct_tags (fun z => mark mu nu n (map z)) n no_double
  rw [Fintype.prod_equiv map _ (fun z => n + mark mu nu n z) (fun _ => rfl)] at t
  exact_mod_cast t.trans (count_marks mu nu w)

#print axioms column_estimate
end PriorCheck.Branch