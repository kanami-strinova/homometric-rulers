import Scalar
namespace AllMean
open Finset
variable {p s n : ℕ}

/-- A direct statement on finite laws. One distribution per estimator is sufficient
for the minimax lower bound. The same n-fold product law appears in the risk. -/
def Hard (p s n : ℕ) (r : ℝ) (g : Rule p n) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Y : Ω → Fin p → ℝ) (m : Fin p → ℝ),
    (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    (univ.filter (fun i => m i ≠ 0)).card ≤ s ∧
    (∀ i, 0 ≤ m i) ∧
    (∀ i, (∑ z, w z * Y z i) = m i) ∧
    (∀ u : Fin p → ℝ, (∑ z, w z * (∑ i, u i * (Y z i-m i))^2) ≤ ∑ i, (u i)^2) ∧
    (s:ℝ)*(r-1)/36 ≤ ∑ y : Fin n → Ω,
      (∏ j, w (y j)) * (∑ i, (g (fun j => Y (y j)) i - m i)^2)

lemma scalar_hard (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r^n=2 ∧ ∀ g : Rule 1 n, Hard 1 1 n r g := by
  have one : (univ : Finset (Fin 1)) = {0} := by decide
  obtain ⟨q,h,r,_,_,_,hr,hr',hm,hg⟩ := scalar_lower hn
  refine ⟨r,hr,hr',?_⟩
  intro g
  obtain ⟨i,hi⟩ := hg (fun x => g (fun j _ => x j) 0)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm i
  refine ⟨Bool,inferInstance,mass q i,(fun z _ => value q h z),
    (fun _ => mean1 h i),h₃,h₂,?_,(fun _ => h₁),(fun _ => h₄),?_,?_⟩
  · exact (card_le_univ _).trans (by simp)
  · intro u
    simp only [one,sum_singleton,mul_pow]
    have e := mul_le_mul_of_nonneg_left h₅ (sq_nonneg (u 0))
    rw [mul_sum,mul_one] at e
    refine le_trans ?_ e
    apply sum_le_sum
    intros
    exact le_of_eq (mul_left_comm _ _ _)
  · have hrr : 1 ≤ r := by
      apply le_of_not_gt
      intro g
      have := pow_le_one₀ hr.le g.le (n:=n)
      linarith
    simp only [one,sum_singleton,Nat.cast_one,one_mul]
    exact le_trans (by linarith : (r-1)/36 ≤ (r-1)/8) hi

theorem all_dimensions_all_samples (hn : 1 ≤ n) (hs : 1 ≤ s) (hsp : s ≤ p) :
    ∃ r : ℝ, 0 < r ∧ r^n=1+(p:ℝ)/s ∧ ∀ g : Rule p n, Hard p s n r g := by
  by_cases hp : p=1
  · have : s=1 := by omega
    subst s p
    obtain ⟨r,hr,hr',hg⟩ := scalar_hard hn
    exact ⟨r,hr,by norm_num; linarith,hg⟩
  obtain ⟨r,k,f,q,h,hr,hr',_,_,hq,hq',_,_,_,hm,hg⟩ :=
    complete_lower hn (by omega) hs hsp
  refine ⟨r,hr,hr',?_⟩
  intro g
  obtain ⟨pos,hpos⟩ := hg g
  obtain ⟨_,_,hs',hz,hmean,hcov⟩ := hm pos
  refine ⟨Fin k × Fin (p/k) → Bool,inferInstance,
    likelihood1 (fun r : Fin k × Fin (p/k) => prob q (pos r.1) r.2),
    obsValue f q h,pad f (target h pos),?_,?_,hs',hz,hmean,hcov,hpos⟩
  · intro z
    apply prod_nonneg
    intro i _
    dsimp [prob,coin]
    split <;> split <;> linarith
  · unfold likelihood1
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => prob_total _ _ _

#print axioms all_dimensions_all_samples
end AllMean

