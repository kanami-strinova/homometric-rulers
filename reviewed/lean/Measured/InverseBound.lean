import InverseObserved
import Content
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I K J : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype J]
set_option maxHeartbeats 800000

def shaped (N n : ℕ) (d : K → ℕ) (g : K → ℝ) :=
  ∀ k, ∃ row col : Fin (d k) → ℕ, (∀ i, row i < n/32) ∧
    g k = content (N/2) row col / (d k).factorial

lemma inv_bound {N n : ℕ} (hn : 0 < n) (block : n ≤ 4*N) {d : K → ℕ}
    {g : K → ℝ} (s : shaped N n d g) (c : K → J → ℝ) :
    (∑ k, ∑ i, (c k i)^2 / g k) ≤
    ∑ k, ((d k).factorial * (96/(n:ℝ))^(d k)) *
      ((∑ i, (c k i)^2) / (9:ℝ)^(d k)) := by
  apply sum_le_sum
  intro k _
  obtain ⟨r,l,small,e⟩ := s k
  have a := variance_factor hn block r l small
  simp only [Fintype.card_fin] at a
  let z := ∑ i, (c k i)^2
  have zz : 0 ≤ z := sum_nonneg fun _ _ => sq_nonneg _
  rw [← sum_div,e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity))
  apply le_of_eq
  have pos : (9:ℝ)^d k ≠ 0 := by positivity
  unfold z at *
  rw [div_div_eq_mul_div]
  have cp : 0 < content (N/2) r l :=
    lt_of_lt_of_le (pow_pos (by exact_mod_cast (show 0 < N/2+1-n/32 by omega)) _)
      (row_lower r l small)
  field_simp
  ring

theorem by_degree {N n M : ℕ} (hn : 0 < n) (block : n ≤ 4*N) {d : K → ℕ}
    {g : K → ℝ} (s : shaped N n d g) (c : K → J → ℝ)
    (order : ∀ k, d k ∈ Icc 1 M) (D : ℕ → ℝ)
    (norms : ∀ j ∈ Icc 1 M,
      (∑ k, if d k = j then ∑ i, (c k i)^2 else 0) ≤ (9:ℝ)^j * D j) :
    (∑ k, ∑ i, (c k i)^2 / g k) ≤
    ∑ j ∈ Icc 1 M, (j.factorial * (96/(n:ℝ))^j) * D j := by
  refine (inv_bound hn block s c).trans ?_
  let w := fun (j : ℕ) => j.factorial * (96/(n:ℝ))^j
  let e := fun (k : K) (j : ℕ) => if d k = j then ∑ i, (c k i)^2 else 0
  have u (k : K) : (∑ j ∈ Icc 1 M, w j * (e k j / 9^j)) =
      w (d k) * ((∑ i, (c k i)^2) / 9^(d k)) := by
    rw [sum_eq_single_of_mem (d k) (order k)]
    · simp [e]
    · intro j _ hj; simp [e,Ne.symm hj]
  change (∑ k, w (d k) * _) ≤ _
  simp_rw [←u]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum,←sum_div]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : (0:ℝ) < 9^j)).mpr ((norms j hj).trans_eq (mul_comm _ _)))
    (by unfold w;positivity)

theorem observed_bound {N n M : ℕ} (hn : 0 < n) (block : n ≤ 4*N)
    {T : Mx I → J → ℝ} {P : Mx I → K → Fn (Axis I)}
    {G : Mx I → K → ℝ} {c : Mx I → K → J → ℝ}
    {U : Mx I → Mx I → K → ℝ}
    (data : ∀ A : Mx I, A.PosDef → Frame (Fin (N/2)) A (P A) (G A) (U A))
    (target : ∀ A : Mx I, A.PosDef → expansion T A (c A) (U A))
    {S : Matrix I I ℝ} (hs : S.PosDef) (v : J → ℝ)
    {d : K → ℕ} (s : shaped N n d (G (Stat.embed S)))
    (order : ∀ k, d k ∈ Icc 1 M) (D : ℕ → ℝ)
    (norms : ∀ j ∈ Icc 1 M,
      (∑ k, if d k = j then ∑ i, (c (Stat.embed S) k i)^2 else 0) ≤ (9:ℝ)^j * D j) :
    let f := realRule N (statistic T P G c)
    Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
    (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) ≤
      (∑ i, (T (Stat.embed S) i - v i)^2) +
        ∑ j ∈ Icc 1 M, (j.factorial * (96/(n:ℝ))^j) * D j := by
  obtain ⟨h,e⟩ := ((observed_exact N data target).2 S hs).2 v
  exact ⟨h,e.le.trans (add_le_add le_rfl (by_degree hn block s _ order D norms))⟩

#print axioms observed_bound
#print axioms inv_bound
#print axioms by_degree
end PriorCheck.Inverse