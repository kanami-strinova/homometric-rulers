import Block25
import Mathlib.Tactic.Tauto
open Finset
noncomputable section
namespace Chol.Bellman
open Pareto
variable {V : Type} [DecidableEq V] {G : Rel V} {S T U : Finset V} {f : ℕ → ℕ}

omit [DecidableEq V] in
lemma commute (s : Sym G) (x y : V) : elim (elim G x) y = elim (elim G y) x := by
  funext i j
  apply propext
  have e : G x y ↔ G y x := ⟨fun h => s h,fun h => s h⟩
  unfold elim
  rw [e]
  tauto

omit [DecidableEq V] in
lemma perm (s : Sym G) {a b : List V} (p : a.Perm b) :
    a.foldl elim G = b.foldl elim G := by
  induction p generalizing G with
  | nil => rfl
  | cons _ _ ih => exact ih (symElim s)
  | swap x y a => simp only [List.foldl_cons,commute s y x]
  | trans _ _ ih jh => exact (ih s).trans (jh s)

/-- The residual graph depends only on the eliminated subset. -/
def residual (G : Rel V) (T : Finset V) : Rel V := T.toList.foldl elim G

lemma residual_insert (s : Sym G) {x : V} (h : x ∉ T) :
    residual G (insert x T) = elim (residual G T) x := by
  have e := (toList_insert h).trans (List.perm_append_singleton x T.toList).symm
  exact (perm s e).trans (by simp [residual])

/-- Prefix labels. Each transition is checked locally. No estimate on
    unreachable branches is needed outside the subset lattice. -/
structure Bounds (G : Rel V) (S : Finset V) (f : ℕ → ℕ) (L : Finset V → ℕ) : Prop where
  start : L ∅ = 0
  step : ∀ T ⊆ S, ∀ x ∈ S \ T,
    L (insert x T) ≤ L T + f (nb (residual G T) (S \ T) x).card

lemma partial_bound (s : Sym G) {L : Finset V → ℕ} (c : Bounds G S f L)
    (t : T ⊆ S) {z : List ℕ} (p : Play (residual G T) (S \ T) z) :
    L S ≤ L T + cost f z := by
  induction z generalizing T with
  | nil =>
    have no : S \ T = ∅ := by
      generalize h : S \ T = A at p
      cases p
      rfl
    have e : T = S := Subset.antisymm t (sdiff_eq_empty_iff_subset.mp no)
    simp [e]
  | cons d z ih =>
    generalize h : S \ T = A at p
    generalize he : residual G T = H at p
    cases p with
    | @step E R x _ hx r =>
      subst H A
      have i := mem_sdiff.mp hx
      have st := c.step T t x hx
      have rec := ih (insert_subset_iff.mpr ⟨i.1,t⟩) (by
        rw [residual_insert s i.2,sdiff_insert]; exact r)
      rw [cost_cons]
      omega

theorem lower (s : Sym G) {L : Finset V → ℕ} (c : Bounds G S f L)
    (z : List ℕ) (p : Play G S z) : L S ≤ cost f z := by
  simpa [c.start] using partial_bound s c (empty_subset S)
    (z := z) (by simpa [residual] using p)

def score (d : ℕ) := 17 * edges d + flops d

lemma score_eq (z : List ℕ) : cost score z = 17 * cost edges z + cost flops z := by
  induction z with
  | nil => rfl
  | cons d z ih =>
    simp only [cost_cons,ih,score]
    omega

open Cert

theorem base_of_labels {e f l : Finset ℕ → ℕ}
    (he : Bounds (edge graph) (range 25) edges e)
    (hf : Bounds (edge graph) (range 25) flops f)
    (hl : Bounds (edge graph) (range 25) score l)
    (et : e (range 25) = 104) (ft : f (range 25) = 742)
    (lt : l (range 25) = 2527) :
    Base (edge graph) (range 25) := by
  obtain ⟨a,ea,fa,b,eb,fb,_⟩ := witnesses
  refine ⟨?_,⟨_,a,ea,fa⟩,⟨_,b,eb,fb⟩⟩
  intro z hz
  have x := lower symmetry he z hz
  have y := lower symmetry hf z hz
  have w := lower symmetry hl z hz
  rw [score_eq] at w
  omega

#print axioms commute
#print axioms residual_insert
#print axioms lower
#print axioms base_of_labels
end Chol.Bellman
