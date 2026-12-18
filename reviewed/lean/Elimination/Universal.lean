import Frontier
import Values
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
namespace Chol.Universal
open Pareto
variable {V : Type} [DecidableEq V] {S : Finset V} {G : Rel V} {z u v : List ℕ}

lemma ramp_count (k : ℕ) : 2 * cost edges (ramp k) + k = k^2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ramp_succ,cost_cons]
    change 2 * (k + cost edges (ramp k)) + (k+1) = (k+1)^2
    nlinarith

lemma clique_bound (s : Sym G) (p : Run G S ∅ z) {d : ℕ} (h : d ∈ z) :
    (d+1)^2 ≤ 2 * cost edges z + (d+1) := by
  induction z generalizing S with
  | nil => simp at h
  | cons j us ih =>
    cases p with
    | @step _ _ x _ _ c r =>
      rcases List.mem_cons.mp h with rfl|ht
      · obtain ⟨a,_,ha⟩ := root r s c (nb_sub ..)
        rw [cost_cons,ha edges]
        let k := (nb G S x).card
        change (k+1)^2 ≤ 2*(k+(cost edges a + cost edges (ramp k)))+(k+1)
        nlinarith [ramp_count k]
      · rw [cost_cons]
        exact le_trans (ih r ht) (by omega)


def nz (z : List ℕ) : ℝ := z.length + (cost edges z : ℝ)
def work (z : List ℕ) : ℝ := (cost flops z : ℝ)

lemma nz_cons (d : ℕ) (l : List ℕ) : nz (d::l) = (d+1 : ℝ) + nz l := by
  simp only [nz,List.length_cons,cost_cons,edges,Nat.cast_add,Nat.cast_one]
  ring

lemma work_cons (d : ℕ) (l : List ℕ) : work (d::l) = (d+1 : ℝ)^2 + work l := by
  simp only [work,cost_cons,flops,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  ring

lemma cauchy_aux (a b : ℝ) (z : List ℕ) :
    2*a*b*nz z ≤ a^2*work z + b^2*(z.length:ℝ) := by
  induction z with
  | nil => simp [nz,work]
  | cons d l ih =>
    rw [nz_cons,work_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith [sq_nonneg (a*(d+1)-b)]

lemma cauchy (z : List ℕ) : nz z ^ 2 ≤ (z.length:ℝ) * work z := by
  by_cases h : z.length = 0
  · simp [List.length_eq_zero_iff.mp h, nz,work]
  have pos : (0:ℝ) < z.length := by exact_mod_cast Nat.pos_of_ne_zero h
  apply le_of_mul_le_mul_left _ pos
  nlinarith [cauchy_aux z.length (nz z) z]

lemma sum_bound (a b : ℝ) (z : List ℕ) (h : ∀ i ∈ z, a*(i+1 : ℝ) ≤ b) :
    a*work z ≤ b*nz z := by
  induction z with
  | nil => simp [nz,work]
  | cons d l ih =>
    have rest := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have fst := mul_le_mul_of_nonneg_right (h d (List.mem_cons_self))
      (show 0 ≤ (d+1 : ℝ) by positivity)
    rw [nz_cons,work_cons]
    nlinarith

/-- Universal ratio bound in cross-multiplied form, requiring only
    that u creates no more fill than v. In particular this covers a
    minimum-fill order against any FLOPs minimizer. -/
theorem ratio (s : Sym G) (p : Play G S u) (q : Play G S v)
    (h : cost edges u ≤ cost edges v) (r : ℝ) (hr : r^2 = 2 * (S.card:ℝ)) :
    (r - 1/2) * work u ≤ (S.card:ℝ) * work v := by
  obtain ⟨H,sh,_,ph⟩ := p.complete s
  have d : ∀ i ∈ u, (r-1/2)*(i+1 : ℝ) ≤ nz v := by
    intro i hi
    have he := clique_bound sh ph hi
    have hh : ((i:ℝ)+1)^2 ≤ 2 * (cost edges v : ℝ) + ((i:ℝ)+1) := by
      exact_mod_cast (show (i+1)^2 ≤ 2*cost edges v + (i+1) by omega)
    rw [nz,q.len]
    nlinarith [sq_nonneg (r - ((i:ℝ)+1))]
  have ne : nz u ≤ nz v := by
    rw [nz,nz,p.len,q.len]
    have hp : (cost edges u : ℝ) ≤ cost edges v := by exact_mod_cast h
    linarith
  have nn : 0 ≤ nz v := by unfold nz; positivity
  calc
    _ ≤ nz v * nz u := sum_bound _ _ _ d
    _ ≤ nz v * nz v := mul_le_mul_of_nonneg_left ne nn
    _ ≤ _ := by rw [← sq,← q.len]; exact cauchy v

#print axioms ratio
end Chol.Universal
