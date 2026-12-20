import GaussianMoment
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A : Type} [Fintype A]

def major (c : Bool) (w : A → I → ℝ) (m : ℕ) (L : ℝ) (x : I → ℝ) : ℝ :=
  2*L * (1 + (1/(2*L)^(2*m))*(∑ a, score c (w a) x ^ (2*m)))

lemma major_ge (c : Bool) (w : A → I → ℝ) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hp : 0 < L) (x : I → ℝ) (a : A) :
    |score c (w a) x| ≤ major c w m L x := by
  let S := ∑ a, score c (w a) x ^ (2*m)
  have nn (j : A) : 0 ≤ score c (w j) x ^ (2*m) := by rw [pow_mul];positivity
  have sn : 0 ≤ S := sum_nonneg (fun i _ => nn i)
  have p : 0 < 2*L := by positivity
  have d : |score c (w a) x| / (2*L) ≤ 1 + (1/(2*L)^(2*m))*S := by
    rcases le_total (|score c (w a) x| / (2*L)) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    refine le_trans (le_self_pow₀ h (show 2*m ≠ 0 by omega)) ?_
    rw [div_pow,pow_mul,sq_abs,←pow_mul,one_div,inv_mul_eq_div]
    exact le_add_of_nonneg_of_le zero_le_one
      (div_le_div_of_nonneg_right (single_le_sum (f:=fun j => score c (w j) x ^ (2*m))
        (fun i _ => nn i) (mem_univ a)) (by positivity))
  unfold major
  rw [mul_comm (2*L)]
  exact (div_le_iff₀ p).mp d

theorem major_moment (c : Bool) (w : A → I → ℝ) (m : ℕ)
    {L : ℝ} (hp : 0 < L) (card : Fintype.card A ≤ 2^(2*m))
    (hw : ∀ a i, 4*((2*m:ℕ):ℝ)*|w a i| ≤ L)
    (hs : ∀ a, 4*((2*m:ℕ):ℝ)*(∑ i, w a i^2) ≤ L^2) :
    ∃ z, Moment (major c w m L) z ∧ z ≤ 4*L := by
  choose v mv bv using fun a => (bound c (w a) _ hp (hw a) (hs a)).1
  have msum' := msum univ (fun a x => score c (w a) x ^ (2*m)) v (fun a _ => mv a)
  refine ⟨_,((mconst 1).add (msum'.smul (1/(2*L)^(2*m)))).smul (2*L),?_⟩
  have h : ∑ a, v a ≤ (2*L)^(2*m) := by
    refine le_trans (sum_le_sum (s:=univ) fun a _ => (le_abs_self _).trans (bv a)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
  have t : (1/(2*L)^(2*m))*(∑ a,v a) ≤ 1 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),one_mul];exact h
  linarith only [mul_le_mul_of_nonneg_left t hp.le]

#print axioms major_moment
end LinearCode.Gauss
