import ShortTypes
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

variable {I J : Type}

/-- Fraction-free elimination. Independent rows yield a square submatrix with
    independent columns, even when there are no rows. -/
theorem minor (S : Finset I) (T : Finset J) (M : I → J → ℤ)
    (ind : ∀ z : I → ℤ, (∀ j ∈ T, (∑ i ∈ S, z i * M i j) = 0) → ∀ i ∈ S, z i = 0) :
    ∃ U : Finset J, U ⊆ T ∧ U.card = S.card ∧
      ∀ z : J → ℤ, (∀ i ∈ S, (∑ j ∈ U, z j * M i j) = 0) → ∀ j ∈ U, z j = 0 := by
  induction S using Finset.induction_on generalizing M T with
  | empty => exact ⟨∅,empty_subset _,rfl,fun _ _ j hj => by simp at hj⟩
  | @insert a S ha ih =>
    have pivot : ∃ b ∈ T, M a b ≠ 0 := by
      apply Classical.byContradiction
      intro h
      have z := ind (fun i => if i = a then 1 else 0) (by
        intro j hj
        have zero : M a j = 0 := Classical.byContradiction fun bad => h ⟨j,hj,bad⟩
        simp [ite_mul,zero]) a (mem_insert_self ..)
      simp at z
    obtain ⟨b,hb,ne⟩ := pivot
    let N := fun i j => M a b * M i j - M i b * M a j
    have rows : ∀ z : I → ℤ, (∀ j ∈ T.erase b, (∑ i ∈ S, z i * N i j) = 0) →
        ∀ i ∈ S, z i = 0 := by
      intro z hz
      let y := fun i => if i = a then -(∑ t ∈ S, z t * M t b) else z i * M a b
      have ey (i) (hi : i ∈ S) : y i = z i * M a b := if_neg (by rintro rfl; exact ha hi)
      have rel (j) (hj : j ∈ T) : (∑ i ∈ insert a S, y i * M i j) = 0 := by
        have h : (∑ i ∈ S, z i * N i j) = 0 := by
          by_cases e : j = b
          · subst j;exact sum_eq_zero fun i _ => by unfold N;ring
          · exact hz _ (mem_erase.mpr ⟨e,hj⟩)
        rw [sum_insert ha,show y a = _ from if_pos rfl,neg_mul,sum_mul,← sum_neg_distrib,←sum_add_distrib]
        refine Eq.trans (sum_congr rfl ?_) h
        intro i hi
        rw [ey i hi]
        unfold N
        ring
      intro i hi
      have h := ind y rel i (mem_insert_of_mem hi)
      rw [ey i hi] at h
      exact (mul_eq_zero.mp h).resolve_right ne
    obtain ⟨U,sub,card,cols⟩ := ih _ N rows
    have out : b ∉ U := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert b U,insert_subset hb (sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_not_mem out,card_insert_of_not_mem ha,card]
    intro z hz
    have rel (i) (hi : i ∈ insert a S) : (∑ j ∈ U, z j * M i j) = -(z b * M i b) := by
      have h := hz i hi
      rw [sum_insert out] at h
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    have h (i) (hi : i ∈ S) : (∑ j ∈ U, z j * N i j) = 0 := by
      calc
        _ = M a b * (∑ j ∈ U, z j * M i j) - M i b * (∑ j ∈ U, z j * M a j) := by
          rw [mul_sum,mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by unfold N;ring
        _ = 0 := by rw [rel i (mem_insert_of_mem hi),rel a (mem_insert_self ..)];ring
    have small := cols z h
    intro j hj
    rcases mem_insert.mp hj with e|mem
    · subst j
      have zero := hz a (mem_insert_self ..)
      rw [sum_insert out,sum_eq_zero (fun j hj => by rw [small j hj,zero_mul]),add_zero] at zero
      exact (mul_eq_zero.mp zero).resolve_right ne
    · exact small j mem

variable [Fintype I] [Fintype J]

theorem size_bound (M : I → J → ℤ)
    (ind : ∀ z : I → ℤ, (∀ j, (∑ i, z i * M i j) = 0) → ∀ i, z i = 0) :
    Fintype.card I ≤ Fintype.card J := by
  obtain ⟨U,_,e,_⟩ := minor univ univ M
    (fun z hz i _ => ind z (fun j => hz j (mem_univ _)) i)
  rw [card_univ] at e
  exact e ▸ card_le_univ U

#print axioms minor
#print axioms size_bound
end SRGAudit.Plant.Short
