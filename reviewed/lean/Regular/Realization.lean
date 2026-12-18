import Planting
import RecoverProfile
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {M X L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
  [AddCommGroup L] {m k : ℕ}

omit [Fintype X] [Fintype L] [DecidableEq L] in
theorem good_matrix (w : Pairing L) (s : X → X ≃ L)
    (d : ∀ x, s x x = 0) (a b : M → X) (ms : List M) :
    SignMatrix (matrix w s (signs a b ms)) := by
  constructor
  · rintro ⟨x,u⟩
    simp only [matrix,Pairing.host,d,w.zero,mul_one,signs_square]
  · rintro ⟨x,u⟩ ⟨y,v⟩
    unfold matrix Pairing.host;ring
  · rintro ⟨x,u⟩ ⟨y,v⟩
    simp only [matrix,Pairing.host]
    rw [mul_mul_mul_comm, w.sq, mul_one, mul_mul_mul_comm, w.sq, mul_one,
      mul_mul_mul_comm, signs_square, signs_square, one_mul]

abbrev Points (m : ℕ) := (Fin m → Bit) × (Fin m → Bit)

/-- Graphs are represented by their symmetric sign matrix W, adjacency = adj W. -/
def regular (W : Points m → Points m → ℤ) :=
  let q := (2:ℤ)^m
  SignMatrix W ∧
  (∀ p, adj W p p = 0) ∧ (∀ p t, adj W p t = adj W t p) ∧
  (∀ p, 2 * ∑ t, adj W p t = q^2-q) ∧
  ∀ p r, p ≠ r → 4 * (∑ t, adj W p t * adj W r t) = q^2-2*q

def threshold (h k : ℕ) := 2*(h+k)+h*(k+1)*cost h k

theorem size_ok {h : ℕ} (big : threshold h k ≤ m) :
    k ≤ m+1 ∧ enough h k (2^m) := by
  have := Nat.lt_two_pow_self (n := m)
  unfold threshold at big
  unfold enough
  omega

variable [Fintype M]

/-- One common host family for a prescribed finite multiset of connected
    minimum-degree-three k-vertex patterns.  Every lower induced-subset count
    is fixed, while at order k we identify the exact signed coordinates. -/
theorem host_family [Nonempty (Fin k)] (C : M → Fin k → Fin k → ℕ)
    (core : ∀ i, Core (C i)) (big : threshold (Fintype.card M*k) k ≤ m) :
    ∃ W : List M → Points m → Points m → ℤ,
      (∀ ms, regular (W ms)) ∧
      (∀ (neg pos : List M), neg.Nodup → pos.Nodup →
        (∀ n < k, ∀ F : Fin n → Fin n → ℤ, countType (W neg) F = countType (W pos) F) ∧
        ∀ A : Fin k → Fin k → ℕ, (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
          (∀ i j, A i j < 2) →
          histogram upper A (W neg) - histogram upper A (W pos) =
            2 * ((2:ℤ)^m)^k * (isoBalance A C pos - isoBalance A C neg)) := by
  obtain ⟨width,rich⟩ := size_ok big
  obtain ⟨s,g,a,b,d,gi,plant⟩ := planted C core (order m)
    (by simpa only [Fintype.card_fin]) (by
      rw [Fintype.card_prod,Fintype.card_fin,order]; exact rich)
  let w := bits (Fin m)
  let W := fun ms => matrix w s (signs a b ms)
  have sign (ms : List M) : SignMatrix (W ms) := good_matrix w s d a b ms
  refine ⟨W,?_,?_⟩
  · intro ms
    have h := switched_parameters w s d a b ms 0
    simp only [order,Nat.cast_pow,Nat.cast_ofNat] at h
    exact ⟨sign ms,h⟩
  intro neg pos hn hp
  constructor
  · intro n lt F
    refine lower_profile (sign neg) (sign pos) ?_ F
    intro z
    obtain ⟨sym,loop,small⟩ := graph_props z
    exact smaller_edges w s upper orient _ sym loop small a b plant
      (by simpa only [Fintype.card_fin]) neg pos hn hp
  · intro A sym loop small
    have e := switch_histogram w s upper orient A sym loop small C g gi
      (fun i => (core i).small) (fun i => (core i).full) a b plant neg pos hn hp
    simpa only [order,Nat.cast_pow,Nat.cast_ofNat,Fintype.card_fin] using e

/-- A simultaneous family of independent directions at fixed lower profiles.
    The finite index set may consist of one representative of each type. -/
theorem axes [DecidableEq M] [Nonempty (Fin k)] (C : M → Fin k → Fin k → ℕ)
    (core : ∀ i, Core (C i)) (sep : ∀ i j, (isos (C i) (C j)).Nonempty → i = j)
    (big : threshold (Fintype.card M*k) k ≤ m) :
    ∃ W : List M → Points m → Points m → ℤ, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ n < k, ∀ F : Fin n → Fin n → ℤ, countType (W []) F = countType (W [j]) F) ∧
      (∀ i j, histogram upper (C i) (W []) - histogram upper (C i) (W [j]) =
         if i = j then 2 * ((2:ℤ)^m)^k else 0) ∧
      (∀ z : M → ℤ, (∀ i, (∑ j, z j *
        (histogram upper (C i) (W []) - histogram upper (C i) (W [j]))) = 0) →
        ∀ j, z j = 0) := by
  obtain ⟨W,p,h⟩ := host_family C core big
  have eq (i j : M) :
      histogram upper (C i) (W []) - histogram upper (C i) (W [j]) =
         if i = j then 2 * ((2:ℤ)^m)^k else 0 := by
    rw [(h [] [j] (by simp) (by simp)).2 _ (core i).sym (core i).diag (core i).small]
    by_cases e : i = j
    · subst j
      have self : (isos (C i) (C i)).Nonempty :=
        ⟨id,mem_isos.mpr ⟨Function.injective_id,fun _ _ => rfl⟩⟩
      simp [isoBalance,self]
    · have no : ¬ (isos (C i) (C j)).Nonempty := fun p => e (sep i j p)
      simp [isoBalance,no,e]
  refine ⟨W,p,fun j => (h [] [j] (by simp) (by simp)).1,eq,?_⟩
  intro z rel i
  have e := rel i
  simp only [eq,mul_ite,mul_zero,Fintype.sum_ite_eq] at e
  exact (mul_eq_zero.mp e).resolve_right (by positivity)

#print axioms good_matrix
#print axioms host_family
#print axioms axes
end SRGAudit.Plant
