import GaussianProject
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A : Type} {n : ℕ}

def gain (c : Bool) (x : Space I) (i : I) := if c then 1+x i else 1

def stat (c : Bool) (Y : Space (Fin n × I)) (i : I) :=
  (∑ t, noise c (Y (t,i)))/(n:ℝ)

def raw (c : Bool) (x σ : Space I) (g : Space (Fin n × I)) (p : Fin n × I) :=
  if c then σ p.2 * g p else x p.2 + g p

def weights (n : ℕ) (c : Bool) (v : A → Space I) (x : Space I) (a : A) (p : Fin n × I) :=
  v a p.2 * gain c x p.2 / (n:ℝ)

lemma stat_score (hn : 0 < n) (c : Bool) (v : A → Space I)
    (x σ : Space I) (hs : ∀ i, (σ i)^2 = 1+x i) (g : Space (Fin n × I)) (a : A) :
    dot (fun i => stat c (raw c x σ g) i - x i) (v a) =
      score c (weights n c v x a) g := by
  unfold dot score
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hx : (∑ _t : Fin n, x i / n) = x i := by
    have p : (0:ℝ) < n := by exact_mod_cast hn
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  unfold stat
  dsimp only
  rw [div_eq_mul_inv,sum_mul]
  conv_lhs => lhs; rhs; rw [← hx]
  rw [←sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  cases c <;> simp [noise,raw,weights,gain,mul_pow,hs] <;> ring

lemma weight_norm (hn : 0 < n) (c : Bool) (v : A → Space I)
    (x : Space I) (h : ∀ i, |x i| ≤ 1/2) (a : A) :
    (∑ p, weights n c v x a p ^ 2) ≤ 4 * norm (v a) / n := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Fintype.sum_prod_type,weights]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold norm
  rw [mul_sum,mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have u : (gain c x i)^2 ≤ 4 := by
    have r := abs_le.mp (h i)
    cases c <;> simp [gain]; nlinarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) p]
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (sq_nonneg (v a i))) (sq_nonneg (n:ℝ))]

#print axioms stat_score
#print axioms weight_norm
end LinearCode.Gauss
