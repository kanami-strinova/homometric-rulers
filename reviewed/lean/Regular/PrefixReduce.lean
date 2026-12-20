import PrefixTransfer
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable {A : Pattern n} {d l μ : ℤ}

lemma forget (h : Profile (n-1) W z) (room : n ≤ Fintype.card V)
    (i : Fin n) (X : J → (Fin n → V) → ℤ)
    (inv : ∀ j l f g, sameExcept i (W j) (W l) f g → X j f = X l g) :
    (∑ j, z j * ∑ f, X j f) = 0 := by
  refine transfer h (by omega) (univ.erase i) (by simp [card_erase_of_mem]) X ?_
  intro j l f g t
  exact inv j l f g (fun u v hu hv => t u (by simp [hu]) v (by simp [hv]))

lemma sum_out (h : Profile (n-1) W z) (room : n ≤ Fintype.card V)
    (i : Fin n) (X : J → (Fin n → V) → ℤ)
    (inv : ∀ j l f g, sameExcept i (W j) (W l) f g →
      (∑ x, X j (Function.update f i x)) = ∑ x, X l (Function.update g i x)) :
    (∑ j, z j * ∑ f, X j f) = 0 := by
  have t := forget h room i (fun j f => ∑ x, X j (Function.update f i x)) inv
  apply mul_left_cancel₀ (show (Fintype.card V:ℤ) ≠ 0 by
    exact_mod_cast Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (i.isLt.trans_le room)))
  simp only [switch_sum] at t
  rw [mul_zero,mul_sum]
  simpa only [mul_left_comm (Fintype.card V:ℤ)] using t

theorem reduce_hist (h : ∀ _ : Fin n, Profile (n-1) W z) (room : n ≤ Fintype.card V)
    (s : ∀ j, SignMatrix (W j)) (sa : Simple A) :
    (∑ j, z j * ∑ f, term A (W j) f) =
      (aut A:ℤ) * ∑ j, z j * histogram upper A (W j) := by
  have collision (p : Dup n) : (∑ j, z j * ∑ f, part A (W j) p f) = 0 := by
    refine sum_out (h p.val.1) room p.val.1 (fun j => part A (W j) p) ?_
    intro j l f g e
    simp only [reduce_part]
    exact agree_part p A e
  simp only [split_weight, mul_add, sum_add_distrib]
  have clean : (∑ j, z j * ∑ p, ∑ f, part A (W j) p f) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun p _ => by simpa only [mul_sum] using collision p
  rw [clean,add_zero,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hist_multiplicity (s j) sa,mul_left_comm]

theorem weighted_low (h : Profile (n-1) W z) (room : n ≤ Fintype.card V)
    (s : ∀ j, Common (W j) d l μ) (sa : Simple A)
    (i : Fin n) (low : (neigh A i).card ≤ 2) :
    (∑ j, z j * ∑ f, term A (W j) f) = 0 := by
  refine sum_out h room i (fun j => term A (W j)) ?_
  intro j t f g e
  simp only [break_row sa (s j).toSignMatrix,break_row sa (s t).toSignMatrix,←sum_mul]
  rw [remove_eq _ i f g e,near_eq (common_moments (s j) (s t)) i low f g e]

#print axioms reduce_hist
#print axioms weighted_low
end SRGAudit.Plant.Prefix
