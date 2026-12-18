import CancelDup
import LowDegree
import SplitTerms
import SameSRG
import MarginProof
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

variable {d l mu : ℤ}
def diff (n : ℕ) (W W' : V → V → ℤ) (F : ↥(graphs n)) : ℤ :=
  countType W F.val - (countType W' F.val : ℤ)

lemma coord_diff (s : SignMatrix W) (s' : SignMatrix W') (A : Pattern n) :
    coord (diff n W W') A = histogram upper A W - histogram upper A W' := by
  rw [hist_expansion s, hist_expansion s', ←sum_sub_distrib]
  unfold coord diff
  simp only [sub_mul]
  exact sum_attach (graphs n)
    (fun F => (countType W F : ℤ) * kernel upper A F - (countType W' F : ℤ)*kernel upper A F)

theorem necessary (lo : 4 ≤ n) (room : n ≤ Fintype.card V)
    (s : Common W d l mu) (s' : Common W' d l mu)
    (counts : ∀ F : SignGraph (n-1), countType W F = countType W' F)
    (A : Pattern n) (sa : Simple A) (bad : ¬Core A) : coord (diff n W W') A = 0 := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have m := marginal lo room counts
  have ss := s.toSignMatrix
  have tt := s'.toSignMatrix
  have e : (∑ f, term A W f) = ∑ f, term A W' f := by
    by_cases c : ∀ a z, reach A a z
    · obtain ⟨i,hi⟩ : ∃ i, (neigh A i).card ≤ 2 := by
        by_contra! no
        exact bad ⟨sa.1,sa.2.2,sa.2.1,c,fun i => no i⟩
      exact low_degree sa ss tt (common_moments s s') m i hi
    · obtain ⟨a,z,h⟩ : ∃ a z, ¬reach A a z := by
        by_contra! notfound; exact c notfound
      exact disconnected sa ss tt m a z h
  have h := no_collisions m A e
  rw [hist_multiplicity ss sa,hist_multiplicity tt sa] at h
  have pos : (0:ℤ) < aut A := by exact_mod_cast aut_pos A
  rw [coord_diff ss tt,sub_eq_zero]
  exact mul_left_cancel₀ pos.ne' h

theorem common_regular {m : ℕ} {G : Points m → Points m → ℤ} (h : regular G) :
    let q := (2:ℤ)^m
    Common G ((q^2-q)/2) ((q^2-2*q)/4) ((q^2-2*q)/4) := by
  refine ⟨h.1,?_,?_⟩
  · intro x
    have e := h.2.2.2.1 x
    omega
  · intro x y ne
    have e := h.2.2.2.2 x y ne
    rw [ite_self]
    omega

#print axioms necessary
#print axioms common_regular
end SRGAudit.Plant.Nec
