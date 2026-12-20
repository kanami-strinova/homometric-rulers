import InverseFinal
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C K L J : Type} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype K] [Fintype J]
    {R : Mx I → Mx I} {X : L → Mx I} {d : K → ℕ} {w : K → L → ℝ} {g : K → ℝ}
    {T : Mx I → J → ℝ} {c : Mx I → K → J → ℝ}
set_option maxHeartbeats 1600000

omit [Fintype K] in
lemma lower_pos {n : ℕ} (hn : 0 < n)
    (lower : ∀ k, ((n:ℝ)/100)^(d k) ≤ (d k).factorial * g k) :
    ∀ k, 0 < g k := by
  intro k
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (lower k)) (by positivity)

lemma inv_lower {n : ℕ} (hn : 0 < n)
    (lower : ∀ k, ((n:ℝ)/100)^(d k) ≤ (d k).factorial * g k) (a : K → J → ℝ) :
    (∑ k, ∑ i, (a k i)^2 / g k) ≤
    ∑ k, ((d k).factorial * (100/(n:ℝ))^(d k)) * (∑ i, (a k i)^2) := by
  apply sum_le_sum
  intro k _
  rw [←sum_div,div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have p := lower_pos hn lower k
  rw [show (100/(n:ℝ)) = ((n:ℝ)/100)⁻¹ by rw [inv_div],inv_pow,←div_eq_mul_inv,
    inv_eq_one_div]
  exact (div_le_div_iff₀ p (by positivity)).mpr (by rw [one_mul]; exact lower k)

theorem by_degree_lower {n M : ℕ} (hn : 0 < n) {d : K → ℕ}
    {g : K → ℝ} (lower : ∀ k, ((n:ℝ)/100)^(d k) ≤ (d k).factorial * g k) (c : K → J → ℝ)
    (order : ∀ k, d k ∈ Icc 1 M) (D : ℕ → ℝ)
    (norms : ∀ j ∈ Icc 1 M,
      (∑ k, if d k = j then ∑ i, (c k i)^2 else 0) ≤ D j) :
    (∑ k, ∑ i, (c k i)^2 / g k) ≤
    ∑ j ∈ Icc 1 M, (j.factorial * (100/(n:ℝ))^j) * D j := by
  refine (inv_lower hn lower c).trans ?_
  let w := fun (j : ℕ) => j.factorial * (100/(n:ℝ))^j
  let e := fun (k : K) (j : ℕ) => if d k = j then ∑ i, (c k i)^2 else 0
  have u (k : K) : (∑ j ∈ Icc 1 M, w j * (e k j)) =
      w (d k) * ((∑ i, (c k i)^2)) := by
    rw [sum_eq_single_of_mem (d k) (order k)]
    · simp [e]
    · intro j _ hj; simp [e,Ne.symm hj]
  change (∑ k, w (d k) * _) ≤ _
  simp_rw [←u]
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (norms j hj)
    (by unfold w;positivity)

theorem real_unscaled (N : ℕ) {n M : ℕ} (hn : 0 < n)
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (hx : ∀ l, (X l).IsHermitian) (order : ∀ k, d k ∈ Icc 1 M)
    (lower : ∀ k, ((n:ℝ)/100)^(d k) ≤ (d k).factorial * g k)
    (diag : ∀ k j, kernelMatrix (N/2) X d w k j = if k = j then g k else 0)
    (target : ∀ A : Mx I, A.PosDef →
      expansion T A (c A) (normalized (N/2) X d w g (R A))) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let f := fun (x : Fin N → I → ℝ) i => p i (Stat.scatter x)
      Measurable f ∧
      ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
        (∀ i, Integrable (fun x => f x i) (Stat.observations hs N) ∧
          (∫ x, f x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
        ∀ (v : J → ℝ) (D : ℕ → ℝ),
          (∀ j ∈ Icc 1 M, (∑ k, if d k = j then ∑ i, (c (Stat.embed S) k i)^2 else 0) ≤
            D j) →
          Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
          (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) ≤
            (∑ i, (T (Stat.embed S) i - v i)^2) +
              ∑ j ∈ Icc 1 M, (j.factorial * (100/(n:ℝ))^j) * D j := by
  obtain ⟨p,hp,m,r⟩ := real_estimator N fac hx (fun k => (mem_Icc.mp (order k)).1)
    (lower_pos hn lower) diag target
  refine ⟨p,hp,m,fun S hs => ⟨(r S hs).1,fun v D e => ?_⟩⟩
  obtain ⟨i,q⟩ := (r S hs).2 v
  exact ⟨i,q.le.trans (add_le_add le_rfl (by_degree_lower hn lower _ order D e))⟩

theorem real_lower_bound (N : ℕ) {n M : ℕ} (hn : 0 < n)
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (hx : ∀ l, (X l).IsHermitian) (order : ∀ k, d k ∈ Icc 1 M)
    (lower : ∀ k, (9*(n:ℝ)/100)^(d k) ≤ (d k).factorial * g k)
    (diag : ∀ k j, kernelMatrix (N/2) X d w k j = if k = j then g k else 0)
    (target : ∀ A : Mx I, A.PosDef →
      expansion T A (c A) (normalized (N/2) X d w g (R A))) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let f := fun (x : Fin N → I → ℝ) i => p i (Stat.scatter x)
      Measurable f ∧
      ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
        (∀ i, Integrable (fun x => f x i) (Stat.observations hs N) ∧
          (∫ x, f x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
        ∀ (v : J → ℝ) (D : ℕ → ℝ),
          (∀ j ∈ Icc 1 M, (∑ k, if d k = j then ∑ i, (c (Stat.embed S) k i)^2 else 0) ≤
            (9:ℝ)^j * D j) →
          Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
          (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) ≤
            (∑ i, (T (Stat.embed S) i - v i)^2) +
              ∑ j ∈ Icc 1 M, (j.factorial * (100/(n:ℝ))^j) * D j := by
  have l : ∀ k, (((9*n:ℕ):ℝ)/100)^(d k) ≤ (d k).factorial * g k := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using lower
  obtain ⟨p,hp,m,r⟩ := real_unscaled N (by positivity : 0 < 9*n) fac hx order l diag target
  refine ⟨p,hp,m,fun S hs => ⟨(r S hs).1,fun v D e => ?_⟩⟩
  obtain ⟨i,q⟩ := (r S hs).2 v (fun j => (9:ℝ)^j * D j) e
  refine ⟨i,q.trans (le_of_eq (congrArg (_ + ·) (sum_congr rfl ?_)))⟩
  intro j _
  have c9 : 100/((9*n:ℕ):ℝ) * 9 = 100/(n:ℝ) := by
    push_cast
    field_simp
    ring
  rw [←mul_assoc,mul_assoc (j.factorial:ℝ),←mul_pow,c9]

#print axioms lower_pos
#print axioms by_degree_lower
#print axioms real_lower_bound
end PriorCheck.Inverse