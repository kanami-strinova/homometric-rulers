import Marginals
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} {W W' : V → V → ℤ} {A : Pattern n}

/-- Keep only those edge factors whose endpoints both lie in U. -/
def piece (A : Pattern n) (W : V → V → ℤ) (U : Fin n → Prop) (f : Fin n → V) : ℤ :=
  ∏ i, ∏ j, if U i ∧ U j then
    (if upper i j then W (f i) (f j) ^ A i j else 1) else 1

def mix (U : Fin n → Prop) (f g : Fin n → V) : Fin n → V :=
  fun i => if U i then f i else g i

def exchange (U : Fin n → Prop) (V : Type) :
    ((Fin n → V) × (Fin n → V)) ≃ ((Fin n → V) × (Fin n → V)) :=
  let e := fun x : (Fin n → V) × (Fin n → V) => (mix U x.1 x.2, mix U x.2 x.1)
  have inv : Function.Involutive e := by
    rintro ⟨f,g⟩
    apply Prod.ext <;> funext i <;> by_cases h : U i <;> simp [e,mix,h]
  ⟨e,e,inv,inv⟩

/-- No factor connects the two pieces, even with repeated labels. -/
lemma split_term (W : V → V → ℤ) (U : Fin n → Prop)
    (cross : ∀ i j, A i j ≠ 0 → (U i ↔ U j)) (f g : Fin n → V) :
    piece A W U f * piece A W (fun i => ¬U i) g = term A W (mix U f g) := by
  simp only [piece,term,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases h : A i j = 0
  · simp [h]
  have e := cross i j h
  by_cases u : U i
  · simp [mix,u,e.mp u]
  · simp [mix,u,mt e.mpr u]

variable [Fintype V]

lemma drop_vertex (m : Marginal n W W') (A : Pattern n)
    (U : Fin n → Prop) (a : Fin n) (out : ¬U a) :
    (∑ f, piece A W U f) = ∑ g, piece A W' U g := by
  apply m a
  intro f g h
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases both : U i ∧ U j
  · have ni : i ≠ a := fun e => out (e ▸ both.1)
    have nj : j ≠ a := fun e => out (e ▸ both.2)
    rw [(h i j ni nj).2]
  · simp [both]

/-- Independent assignments to the two sides differ from a full assignment
    by one complete set of unconstrained spare labels. -/
theorem split_sum (W : V → V → ℤ) (U : Fin n → Prop)
    (cross : ∀ i j, A i j ≠ 0 → (U i ↔ U j)) :
    (∑ f, piece A W U f) * (∑ g, piece A W (fun i => ¬U i) g) =
    (Fintype.card (Fin n → V) : ℤ) * (∑ f, term A W f) := by
  let H := fun p : (Fin n → V) × (Fin n → V) => term A W p.1
  calc
    _ = ∑ p, H (exchange U V p) := by
      rw [Fintype.sum_prod_type,sum_mul]
      apply sum_congr rfl
      intro f _
      rw [mul_sum]
      exact sum_congr rfl fun g _ => split_term W U cross f g
    _ = ∑ p, H p := (exchange U V).sum_comp H
    _ = _ := by
      rw [Fintype.sum_prod_type,mul_sum]
      exact sum_congr rfl fun f _ => by simp [H]

/-- No sign convention on W is required for this part of necessity. -/
theorem disconnected_general [Nonempty V] (sa : Simple A)
    (m : Marginal n W W') (a z : Fin n) (bad : ¬reach A a z) :
    (∑ f, term A W f) = ∑ f, term A W' f := by
  let U := reach A a
  have start : U a := fun _ h _ => h
  have follows (i j : Fin n) (e : A i j ≠ 0) (hi : U i) : U j := by
    have ne : i ≠ j := fun eq => e (eq ▸ sa.2.1 i)
    have small := sa.2.2 i j
    exact fun C s c => c i j (hi C s c) ne (by omega)
  have cross (i j : Fin n) (e : A i j ≠ 0) : U i ↔ U j :=
    ⟨follows i j e,follows j i (by rwa [sa.1 j i])⟩
  apply mul_left_cancel₀ (show (Fintype.card (Fin n → V) : ℤ) ≠ 0 by
    exact_mod_cast (Fintype.card_pos (α := Fin n → V)).ne')
  rw [←split_sum W U cross,←split_sum W' U cross,
    drop_vertex m A U z bad,drop_vertex m A (fun i => ¬U i) a (not_not.mpr start)]

theorem disconnected [Nonempty V] (sa : Simple A) (_s : SignMatrix W)
    (_s' : SignMatrix W') (m : Marginal n W W') (a z : Fin n)
    (bad : ¬reach A a z) :
    (∑ f, term A W f) = ∑ f, term A W' f :=
  disconnected_general sa m a z bad

#print axioms split_term
#print axioms split_sum
#print axioms disconnected_general
#print axioms disconnected
end SRGAudit.Plant.Nec
