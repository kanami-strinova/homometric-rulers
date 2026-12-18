import AutCount
import Host
open Finset Classical
noncomputable section
namespace SRGAudit
variable {I X L M : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [AddCommGroup L] [Fintype L] [DecidableEq L]

/-- The signed sum I over injections into X × L, with one factor per
    unordered pattern edge. O specifies which ordering is used. -/
def edgeSum (O : I → I → Bool) (A : I → I → ℕ) (W : X × L → X × L → ℤ) :=
  ∑ f : I → X, ∑ u : I → L, if separated f u then
    ∏ i, ∏ j, if O i j then W (f i,u i) (f j,u j) ^ A i j else 1 else 0

def matrix (w : Pairing L) (π : X → X ≃ L) (s : X → X → ℤ) (p t : X × L) :=
  w.host π (fun x y => s x y * s y x) p.1 p.2 t.1 t.2

omit [DecidableEq X] [DecidableEq L] in
theorem edgeSum_eq (w : Pairing L) (π : X → X ≃ L) (s : X → X → ℤ)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0) :
    edgeSum O A (matrix w π s) = injMoment w (fun x y => π x y) s A := by
  unfold edgeSum injMoment
  refine sum_congr rfl fun f _ => sum_congr rfl fun u _ => ?_
  split
  · let D := fun i j => (s (f i) (f j) * w.χ (u i) (π (f i) (f j))) ^ A i j
    have factor (i j : I) :
        matrix w π s (f i,u i) (f j,u j) ^ A i j = D i j * D j i := by
      simp only [matrix, Pairing.host, D, ← sym i j, ← mul_pow]
      congr 1
      ring
    let U := fun i j => if O i j then D i j else 1
    let V := fun i j => if O j i then D i j else 1
    have one (i j : I) : (if O i j then D i j * D j i else 1) = U i j * V j i := by
      unfold U V
      split <;> simp
    have two (i j : I) : U i j * V i j = D i j := by
      by_cases h : i = j
      · subst j
        simp [U,V,D,loop]
      · have ht := orientation i j h
        unfold U V
        revert ht
        cases O i j <;> cases O j i <;> simp
    simp only [factor, one, prod_mul_distrib]
    rw [prod_comm (f := fun i j => V j i), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => two i j
  · rfl

def isoBalance (A : I → I → ℕ) (C : M → I → I → ℕ) (ms : List M) : ℤ :=
  (ms.map (fun i => if (isos A (C i)).Nonempty then (1:ℤ) else 0)).sum

theorem normalize_list {A : I → I → ℕ} (small : ∀ i j, A i j < 2)
    (C : M → I → I → ℕ) (g : M → I → X)
    (gi : ∀ m, Function.Injective (g m)) (sc : ∀ m i j, C m i j < 2)
    (full : ∀ m i, ∃ j, C m i j = 1) (ms : List M) :
    (ms.map fun i => (copies A (parity (C i) (g i)) : ℤ)).sum =
      aut A * isoBalance A C ms := by
  unfold isoBalance
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left ?_
  intro m _
  rw [copies_aut (gi m) small (sc m) (full m)]
  split <;> simp

theorem normalized_switch (w : Pairing L) (π : X → X ≃ L)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2)
    (C : M → I → I → ℕ) (g : M → I → X)
    (gi : ∀ m, Function.Injective (g m)) (sc : ∀ m i j, C m i j < 2)
    (full : ∀ m i, ∃ j, C m i j = 1)
    (a b : M → X) (F : Family (fun x y => π x y) a b
      (fun i => parity (C i) (g i)) (Fintype.card I))
    (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup) :
    edgeSum O A (matrix w π (signs a b neg)) - edgeSum O A (matrix w π (signs a b pos)) =
    2 * (Fintype.card L : ℤ)^Fintype.card I * aut A *
      (isoBalance A C pos - isoBalance A C neg) := by
  rw [edgeSum_eq w π _ O orientation A sym loop, edgeSum_eq w π _ O orientation A sym loop,
    signed_many_injective w sym loop small F le_rfl neg pos hn hp, if_pos rfl,
    normalize_list small C g gi sc full, normalize_list small C g gi sc full]
  ring

theorem smaller_edges (w : Pairing L) (π : X → X ≃ L)
    (O : I → I → Bool) (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2)
    {T : M → X → X → ℕ} {k : ℕ} (a b : M → X)
    (F : Family (fun x y => π x y) a b T k) (lt : Fintype.card I < k)
    (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup) :
    edgeSum O A (matrix w π (signs a b neg)) = edgeSum O A (matrix w π (signs a b pos)) := by
  apply sub_eq_zero.mp
  rw [edgeSum_eq w π _ O orientation A sym loop, edgeSum_eq w π _ O orientation A sym loop,
    signed_many_injective w sym loop small F lt.le neg pos hn hp, if_neg lt.ne]

omit [Fintype X] in
lemma signs_square (a b : M → X) (ms : List M) (x y : X) :
    signs a b ms x y * signs a b ms x y = 1 := by
  induction ms with
  | nil => rfl
  | cons i ms ih =>
    rw [signs]
    unfold flip
    split <;> simp [ih]

theorem switched_parameters (w : Pairing L) (π : X → X ≃ L)
    (hz : ∀ x, π x x = 0) (a b : M → X) (ms : List M) (x0 : X) :
    let W := matrix w π (signs a b ms)
    let q := (Fintype.card L : ℤ)
    (∀ p, adj W p p = 0) ∧ (∀ p t, adj W p t = adj W t p) ∧
    (∀ p, 2 * ∑ t, adj W p t = q^2-q) ∧
    ∀ p r, p ≠ r → 4 * (∑ t, adj W p t * adj W r t) = q^2-2*q := by
  refine host_parameters w π hz (fun x y => signs a b ms x y * signs a b ms y x)
    ?_ (fun x => signs_square a b ms x x) (fun x y => mul_comm _ _) x0
  intro x y
  rw [mul_mul_mul_comm, signs_square, signs_square, one_mul]
end SRGAudit

