import PrefixReduce
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable {A : Pattern n}

theorem same_piece (G H : V → V → ℤ)
    (fix : ∀ F : SignGraph r, countType G F = countType H F)
    (space : r ≤ Fintype.card V) (U : Fin n → Prop) (small : (univ.filter U).card ≤ r)
    (A : Pattern n) :
    (∑ f, piece A G U f) = ∑ f, piece A H U f := by
  let M := fun b : Bool => if b then G else H
  let c : Bool → ℤ := fun b => if b then 1 else -1
  have eq : Profile r M c := by
    intro F
    simp [Fintype.sum_bool,c,M,fix]
  have test : ∀ j l f g, agreeOn (univ.filter U) (M j) (M l) f g →
      piece A (M j) U f = piece A (M l) U g := by
    intro j l f g t
    refine prod_congr rfl fun i _ => prod_congr rfl fun a _ => ?_
    by_cases h : U i ∧ U a
    · rw [(t i (mem_filter.mpr ⟨mem_univ _,h.1⟩) a (mem_filter.mpr ⟨mem_univ _,h.2⟩)).2]
    · simp [h]
  have e := transfer eq space (univ.filter U) small (fun j => piece A (M j) U) test
  apply sub_eq_zero.mp
  simpa [Fintype.sum_bool,c,M,←sub_eq_add_neg] using e

theorem small_component (h : Profile (n-1) W z) (room : n ≤ Fintype.card V)
    (fix : ∀ j l, ∀ F : SignGraph r, countType (W j) F = countType (W l) F)
    (space : r ≤ Fintype.card V) (sa : Simple A)
    (a : Fin n) (small : (univ.filter (reach A a)).card ≤ r) :
    (∑ j, z j * ∑ f, term A (W j) f) = 0 := by
  rcases isEmpty_or_nonempty J with empty | hb
  · simp
  let b : J := Classical.choice hb
  letI : Nonempty V := Fintype.card_pos_iff.mp
    (lt_of_le_of_lt (Nat.zero_le _) (a.isLt.trans_le room))
  let U := reach A a
  have start : U a := fun _ h _ => h
  have follows (i j : Fin n) (e : A i j ≠ 0) (hi : U i) : U j := by
    have ne : i ≠ j := fun eq => e (eq ▸ sa.2.1 i)
    have bound := sa.2.2 i j
    exact fun C s c => c i j (hi C s c) ne (by omega)
  have cross (i j : Fin n) (e : A i j ≠ 0) : U i ↔ U j :=
    ⟨follows i j e,follows j i (by rwa [sa.1 j i])⟩
  have rem : (∑ j, z j * ∑ f, piece A (W j) (fun i => ¬ U i) f) = 0 := by
    refine forget h room a (fun j => piece A (W j) (fun i => ¬ U i)) ?_
    intro j l f g t
    refine prod_congr rfl fun i _ => prod_congr rfl fun w _ => ?_
    by_cases both : ¬U i ∧ ¬U w
    · rw [(t i w (fun e => both.1 (e.symm ▸ start)) (fun e => both.2 (e.symm ▸ start))).2]
    · simp [both]
  apply mul_left_cancel₀ (show (Fintype.card (Fin n → V) : ℤ) ≠ 0 by
    exact_mod_cast (Fintype.card_pos (α := Fin n → V)).ne')
  rw [mul_zero,←mul_zero (∑ f, piece A (W b) U f),←rem,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,←split_sum (W j) U cross,same_piece (W j) (W b) (fix j b) space U small A,
    mul_left_comm]

#print axioms same_piece
#print axioms small_component
end SRGAudit.Plant.Prefix
