import Experiment
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
namespace AllMean
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def likelihood1 (v : ι → Bool → ℝ) (y : ι → Bool) :=
  ∏ i, v i (y i)

lemma cov_entry (v a : ι → Bool → ℝ)
    (hv : ∀ i, ∑ z, v i z = 1) (ha : ∀ i, ∑ z, v i z * a i z = 0)
    (i j : ι) :
    ∑ y, likelihood1 v y * (a i (y i)*a j (y j)) =
      if i=j then (∑ z, v i z*(a i z)^2) else 0 := by
  let P := fun l z => v l z * ((if l=i then a l z else 1) * (if l=j then a l z else 1))
  have e (y : ι → Bool) :
      likelihood1 v y * (a i (y i)*a j (y j)) = ∏ l, P l (y l) := by
    unfold P likelihood1
    rw [prod_mul_distrib,prod_mul_distrib]
    simp
  simp_rw [e]
  rw [← Fintype.prod_sum P]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,←mul_prod_erase _ _ (mem_univ i)]
    have hg : ∏ l ∈ univ.erase i, ∑ z, P l z = 1 := by
      apply prod_eq_one
      intro l hl
      simpa [P,(mem_erase.mp hl).1] using hv l
    rw [hg,mul_one]
    simp [P,pow_two]
  · rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (by simpa [P,h] using ha i)

lemma independent_cov (v a : ι → Bool → ℝ)
    (hv : ∀ i, ∑ z, v i z = 1) (ha : ∀ i, ∑ z, v i z * a i z = 0)
    (hs : ∀ i, ∑ z, v i z * (a i z)^2 ≤ 1) (u : ι → ℝ) :
    (∑ y, likelihood1 v y * (∑ i, u i * a i (y i))^2) ≤ (∑ i, (u i)^2) := by
  let P := fun y i j => (u i * u j) * (likelihood1 v y * (a i (y i)*a j (y j)))
  have e (y : ι → Bool) :
      likelihood1 v y * (∑ i, u i * a i (y i))^2 = ∑ i, ∑ j, P y i j := by
    rw [pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold P
    ring
  simp_rw [e]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  have h (j : ι) : ∑ y, P y i j =
      if i=j then (u i)^2 * (∑ z, v i z*(a i z)^2) else 0 := by
    unfold P
    rw [← mul_sum,cov_entry v a hv ha]
    split
    · next h => rw [h,pow_two]
    · simp
  simp_rw [h]
  simp only [sum_ite_eq,mem_univ,if_true]
  exact mul_le_of_le_one_right (sq_nonneg _) (hs i)

noncomputable def coin (q : ℝ) (z : Bool) : ℝ := if z then q else 1-q
noncomputable def value (q h : ℝ) (z : Bool) : ℝ := if z then h else -h*q/(1-q)
noncomputable def prob (q : ℝ) (i j : ι) (z : Bool) :=
  if j=i then (if z then (1:ℝ) else 0) else coin q z
noncomputable def centered (q h : ℝ) (i j : ι) (z : Bool) :=
  value q h z - (if j=i then h else 0)

omit [Fintype ι] in
lemma moments {q h : ℝ} (_hq : 0 < q) (hq' : q < 1) (hh : q*h^2 ≤ 1-q) (i j : ι) :
    (∑ z, prob q i j z) = 1 ∧ (∑ z, prob q i j z * centered q h i j z) = 0 ∧
    (∑ z, prob q i j z * (centered q h i j z)^2) ≤ 1 := by
  have hl : 0 < 1-q := by linarith
  by_cases e : j=i
  · simp [Fintype.sum_bool,prob,centered,value,e]
  · simp only [Fintype.sum_bool,prob,centered,value,coin,if_neg e,
      Bool.false_eq_true, if_false,if_true,sub_zero]
    refine ⟨by ring,?_,?_⟩
    · field_simp
      ring
    · have he : q*h^2+(1-q)*(-h*q/(1-q))^2 = q*h^2/(1-q) := by
        field_simp
        ring
      rw [he, div_le_iff₀ hl]
      nlinarith

theorem block_covariance {q h : ℝ} (hq : 0 < q) (hq' : q < 1) (hh : q*h^2 ≤ 1-q)
    {s b : ℕ} (pos : Fin s → Fin b) (u : Fin s × Fin b → ℝ) :
    (∑ y, likelihood1 (fun p : Fin s × Fin b => prob q (pos p.1) p.2) y *
     (∑ p, u p * centered q h (pos p.1) p.2 (y p))^2) ≤ ∑ p, (u p)^2 := by
  exact independent_cov _ _ (fun _ => (moments hq hq' hh _ _).1)
    (fun _ => (moments hq hq' hh _ _).2.1) (fun _ => (moments hq hq' hh _ _).2.2) _

#print axioms moments
#print axioms block_covariance
end AllMean


