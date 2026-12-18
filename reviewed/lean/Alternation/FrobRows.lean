import NetBounds
import Mathlib.Data.Fintype.BigOperators
open Finset
noncomputable section
namespace Ranking.Thickening
variable {I : Type} [Fintype I] {a : Sq I} {s : ℝ}

/-- No square roots are needed to test the row norm. If its squared
    energy exceeds s², the vector 2s u/(energy u + s²) is a witness. -/
lemma row_energy (hs : 0 < s) (op : Bound a s) (i : I) :
    energy (fun j => a (i,j)) ≤ s^2 := by
  classical
  let e := fun j => if j = i then (1:ℝ) else 0
  let u := fun j => a (i,j)
  let E := energy u
  by_contra! h
  change s^2 < E at h
  have hE : 0 < E := lt_trans (by positivity) h
  let w := 2*s/(E+s^2)
  let z := fun j => w*u j
  have eh : energy e ≤ 1 := by simp [energy,e,ite_pow]
  have ez : energy z ≤ 1 := by
    have e1 : energy z = w^2 * E := by
      simp only [energy,z,E,u,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e1]
    unfold w
    rw [div_pow,div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith only [sq_nonneg (E-s^2)]
  have eq : form a e z = w * E := by
    rw [form,Fintype.sum_prod_type,sum_eq_single i]
    · simp only [z,e,if_true,one_mul,E,energy,mul_sum,u]
      exact sum_congr rfl fun j _ => by ring
    · intro j _ ne
      simp [e,ne]
    · simp
  have bad : s < w*E := by
    unfold w
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h hs]
  linarith only [bad,eq,(le_abs_self _).trans (op e z eh ez)]

theorem frobenius (hs : 0 < s) (op : Bound a s) :
    energy a ≤ (Fintype.card I:ℝ)*s^2 := by
  rw [energy,Fintype.sum_prod_type]
  have h := sum_le_sum (s:=univ) (fun i _ => row_energy hs op i)
  rw [sum_const,nsmul_eq_mul,card_univ] at h
  exact h

theorem needed_energy_bounds {K S : Set (Sq I)} {N : Finset (Arr I)} {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (net : Net N)
    (spec : ∀ v ∈ S, ∃ u, Bound v u ∧ Sharp v u)
    (base : ∀ v ∈ K, Bound v (r/4)) :
    (∀ v ∈ K, energy v ≤ (Fintype.card I:ℝ)/16) ∧
    (∀ v ∈ slabs S N, energy v ≤ (Fintype.card I:ℝ)) := by
  constructor
  · intro v hv
    refine (frobenius (by positivity) (base v hv)).trans ?_
    have h : (r/4)^2 ≤ 1/16 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]
  intro v hv
  obtain ⟨u,op,sharp⟩ := spec v hv.1
  have b : Bound v 1 := fun x y hx hy => (op x y hx hy).trans (net_bound net hv op sharp)
  simpa using frobenius zero_lt_one b

#print axioms frobenius
#print axioms needed_energy_bounds
end Ranking.Thickening
