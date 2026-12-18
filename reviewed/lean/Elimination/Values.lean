import Together
import Sharp
import Mathlib.Algebra.Order.Group.Defs
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {R : Type*} [AddCommGroup R]
variable {a b ds us : List ℕ} {k : ℕ}
variable {V : Type} [DecidableEq V] {S T A B X Y : Finset V} {v w : V} {G E : Rel V}

def value (f : ℕ → R) : List ℕ → R
  | [] => 0
  | d :: t => f d + value f t

@[simp] lemma val_nil (f : ℕ → R) : value f [] = 0 := rfl
@[simp] lemma val_cons (f : ℕ → R) (d : ℕ) (t : List ℕ) :
    value f (d :: t) = f d + value f t := rfl
@[simp] lemma val_app (f : ℕ → R) (u v : List ℕ) :
    value f (u ++ v) = value f u + value f v := by
  induction u with
  | nil => simp
  | cons d t ih => simp [ih,add_assoc]
lemma val_rep (f : ℕ → R) (n d : ℕ) :
    value f (List.replicate n d) = n • f d := by
  induction n with
  | zero => simp [zero_nsmul]
  | succ n ih => rw [List.replicate_succ,val_cons,ih,succ_nsmul,add_comm]

def stepAt (n i : ℕ) : ℕ := if n ≤ i then 1 else 0
lemma stepInc (n : ℕ) : Inc (stepAt n) := by
  intro a b h
  unfold stepAt
  split <;> split <;> omega

lemma smul_le [PartialOrder R] [IsOrderedAddMonoid R] {x : R} (hx : 0 ≤ x) {i j : ℕ} (le : i ≤ j) : i • x ≤ j • x := by
  induction le with
  | refl => exact le_rfl
  | step h ih =>
    rw [succ_nsmul]
    exact le_trans ih (le_add_of_nonneg_right hx)

lemma val_step (f : ℕ → R) (n : ℕ) (t : List ℕ) :
    value (fun i => f (min i (n+1))) t =
      value (fun i => f (min i n)) t + cost (stepAt (n+1)) t • (f (n+1) - f n) := by
  induction t with
  | nil => simp [zero_nsmul]
  | cons d t ih =>
    rw [val_cons,val_cons,ih,cost_cons,add_nsmul]
    have q : f (min d (n+1)) = f (min d n) + stepAt (n+1) d • (f (n+1) - f n) := by
      by_cases h : n+1 ≤ d
      · simp [stepAt,h,min_eq_right h,min_eq_right (show n ≤ d by omega),add_sub_cancel]
      simp [zero_nsmul,stepAt,h,min_eq_left (show d ≤ n+1 by omega),min_eq_left (show d ≤ n by omega)]
    rw [q]
    ac_rfl

lemma val_cap (f : ℕ → R) (t : List ℕ) {n : ℕ} (h : t.sum ≤ n) :
    value (fun i => f (min i n)) t = value f t := by
  induction t with
  | nil => rfl
  | cons d u ih =>
    rw [List.sum_cons] at h
    rw [val_cons,min_eq_left (by omega),ih (by omega),val_cons]

lemma val_constant (x : R) (t : List ℕ) : value (fun _ => x) t = t.length • x := by
  induction t with
  | nil => simp [zero_nsmul]
  | cons d u ih => rw [val_cons,ih,List.length_cons,succ_nsmul,add_comm]

variable [PartialOrder R] [IsOrderedAddMonoid R]
/-- Natural threshold tests imply all monotone costs in any ordered additive
    commutative group, hence also real costs with an arbitrary constant term. -/
theorem extendCost (len : a.length = b.length) (h : ∀ f, Inc f → cost f a ≤ cost f b)
    (f : ℕ → R) (hf : Monotone f) : value f a ≤ value f b := by
  have caps : ∀ n : ℕ, value (fun i => f (min i n)) a ≤ value (fun i => f (min i n)) b := by
    intro n
    induction n with
    | zero => simp only [Nat.min_zero,val_constant,len,le_refl]
    | succ n ih =>
      rw [val_step,val_step]
      exact add_le_add ih (smul_le (sub_nonneg.mpr (hf (Nat.le_succ n))) (h _ (stepInc _)))
  have l := caps (a.sum+b.sum)
  rwa [val_cap f a (by omega),val_cap f b (by omega)] at l

lemma Play.len (r : Play G S ds) : ds.length = S.card := by
  induction r with
  | nil => rfl
  | step hx _ ih => rw [List.length_cons,ih,card_succ hx]
lemma Run.len (r : Run E S T ds) : ds.length + T.card = S.card := by
  induction r with
  | stop => simp
  | step hx _ _ ih => rw [List.length_cons,card_succ hx]; omega
lemma ramp_len (k : ℕ) : (ramp k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ramp_succ,List.length_cons,ih]

theorem partialGeneral {X : Finset V} (sy : Sym G) (hv : v ∈ S) (hw : w ∈ nb G S v)
    (cl : Clique G ((nb G S v).erase w)) (sub : X ⊆ (nb G S v).erase w)
    {L : V → Finset V} (fan : Fan G S X v w L) (ord : Play G S ds) :
    ∃ u, Play G S ((nb G S v).card :: u) ∧ Play (elim G v) (S.erase v) u ∧
      ∀ f : ℕ → R, Monotone f → value f ((nb G S v).card :: u) + f (X.card+1) ≤
        value f ds + f (nb G S v).card := by
  obtain ⟨u,p,q,h⟩ := partialFan sy hv hw cl sub fan ord
  refine ⟨u,p,q,fun f hf => ?_⟩
  have e : (((nb G S v).card :: u) ++ [X.card+1]).length =
      (ds ++ [(nb G S v).card]).length := by rw [List.length_append,List.length_append,p.len,ord.len]; rfl
  have l := extendCost e (fun g hg => by simpa only [cost_app,cost_cons,cost_nil,Nat.add_zero] using h g hg) f hf
  simpa only [val_app,val_cons,val_nil,add_zero] using l
#print axioms extendCost
#print axioms partialGeneral
end Chol

