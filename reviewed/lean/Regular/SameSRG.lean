import Marginals
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

structure Common (W : V → V → ℤ) (d l mu : ℤ) : Prop extends SignMatrix W where
  degree : ∀ x, ∑ u, adj W x u = d
  pair : ∀ x y, x ≠ y → (∑ u, adj W x u * adj W y u) = if W x y = -1 then l else mu

variable {d l mu : ℤ}
omit [DecidableEq V] in
lemma row (s : Common W d l mu) (x : V) :
    (∑ u, W u x) = (Fintype.card V:ℤ)-2*d := by
  have e (u : V) : W u x = 1 - 2 * adj W x u :=
    (s.sym u x).trans (sign_encoding s.toSignMatrix x u)
  simp only [e,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,s.degree,mul_one]

lemma pair_value (s : Common W d l mu) (x y : V) :
    (∑ u, W u x * W u y) = if x = y then (Fintype.card V:ℤ) else
      (Fintype.card V:ℤ) - 4*d + 4*(if W x y = -1 then l else mu) := by
  by_cases h : x=y
  · subst y
    simp [s.unit]
  have e (u : V) : W u x * W u y = 1 - 2 * adj W x u - 2 * adj W y u +
      4*(adj W x u * adj W y u) := by
    rw [s.sym u x,s.sym u y,sign_encoding s.toSignMatrix x u,sign_encoding s.toSignMatrix y u]
    ring
  simp only [if_neg h,e,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ←mul_sum,s.degree,s.pair _ _ h,mul_one]
  ring

lemma common_moments (s : Common W d l mu) (s' : Common W' d l mu) : Moments W W' := by
  refine ⟨fun x y => (row s x).trans (row s' y).symm,?_⟩
  intro x y z w eq h
  simp only [pair_value s,pair_value s',eq,h]

lemma hist_multiplicity (s : SignMatrix W) (sa : Simple A) :
    (∑ f ∈ embeddings (Fin n) V, term A W f) =
      (aut A:ℤ) * histogram upper A W := by
  let e := Fintype.equivFin V
  let U := fun x y => if e x < e y then W x y else (1:ℤ)
  have hu : undirected U = W := by
    funext x y
    unfold undirected U
    rcases lt_trichotomy (e x) (e y) with h|h|h
    · simp [h,not_lt_of_ge h.le]
    · obtain rfl := e.injective h
      simp [s.diag]
    · simp [h,not_lt_of_ge h.le,s.sym y x]
  conv_rhs => rw [←hu,← signed_histogram U upper orient A sa.1 sa.2.1 sa.2.2]
  refine sum_congr rfl fun f _ => ?_
  have h := factor_one U f upper orient A sa.1 sa.2.1
  rw [hu] at h
  exact h

#print axioms common_moments
#print axioms hist_multiplicity
end SRGAudit.Plant.Nec
