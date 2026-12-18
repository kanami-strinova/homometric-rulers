import TransferInfo

open Finset Lower Joint.Runs
noncomputable section
namespace MAExtra

/-- One-coordinate Cauchy bound with diagonal products included. -/
theorem inverse_test {S : Finset ℤ} {δ v : ℝ} {h : ℕ} {K : ℤ → ℤ → ℝ}
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (inv : Gaussian.Inv S δ K) (opt : Optimal S δ h v) :
    1 ≤ v * mean S (Gaussian.score S K h) h := by
  have pos := optimal_pos hn hu opt
  obtain ⟨W,hw,rw'⟩ := opt.1
  have sc : Fisher.Scores S δ (h+1) (Gaussian.score S K) :=
    fun j _ => Gaussian.score_eq inv j
  have cross_eq := Fisher.cross_score sc (Nat.lt_succ_self h) W
  rw [hw h,if_pos rfl] at cross_eq
  have ss : risk S δ (Gaussian.score S K h) = mean S (Gaussian.score S K h) h :=
    Fisher.cross_score sc (Nat.lt_succ_self h) _
  have z := risk_nonneg S hn hu (fun p => W p - v*Gaussian.score S K h p)
  rw [risk_expand,rw',cross_sym,cross_eq,ss] at z
  apply le_of_mul_le_mul_left _ pos
  linarith only [z]

/-- There are at most two sites at a prescribed distance from i, and one
when h = 0. The latter case can use the same upper bound. -/
lemma row_bound {S : Finset ℤ} {s : ℝ} {K : ℤ → ℤ → ℝ}
    (km : ∀ x ∈ S, ∀ y ∈ S, s*K x y ≤ 2) {v : ℤ} (hv : v ∈ S)
    (h : ℕ) (i : ℤ) : s*(∑ t ∈ S, Gaussian.M h i t * K v t) ≤ 4 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ S, ((if t = i+h then (2:ℝ) else 0) + (if t = i-h then (2:ℝ) else 0)) := by
      apply sum_le_sum
      intro t ht
      unfold Gaussian.M
      have cap := km v hv t ht
      have close : |t-i| = (h:ℤ) → t = i+h ∨ t = i-h := by
        intro e
        have := (abs_eq (by positivity : (0:ℤ) ≤ h)).mp e
        omega
      split_ifs <;> first | omega | linarith
    _ ≤ 4 := by
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
      split_ifs <;> norm_num

lemma full_bound {S : Finset ℤ} {δ s : ℝ} {K : ℤ → ℤ → ℝ}
    (hn : 0 ≤ δ) (kn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y)
    (km : ∀ x ∈ S, ∀ y ∈ S, s*K x y ≤ 2)
    (ks : ∀ x ∈ S, δ*(∑ y ∈ S,K x y) ≤ 1)
    {u v : ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : ℕ) :
    δ*s*Gaussian.full S K h u v ≤ 4 := by
  unfold Gaussian.full
  calc
    _ ≤ δ*(∑ i ∈ S, K u i) * 4 := by
      rw [mul_sum,mul_sum _ _ δ,sum_mul]
      apply sum_le_sum
      intro i hi
      have e := mul_le_mul_of_nonneg_left (row_bound km hv h i)
        (mul_nonneg hn (kn u hu i hi))
      linarith only [e]
    _ ≤ 4 := by linarith only [ks u hu]

lemma full_nonnegative {S : Finset ℤ} {K : ℤ → ℤ → ℝ}
    (kn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y) {u v : ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : ℕ) :
    0 ≤ Gaussian.full S K h u v := by
  refine sum_nonneg fun i hi => mul_nonneg (kn u hu i hi) ?_
  refine sum_nonneg fun t ht => mul_nonneg ?_ (kn v hv t ht)
  unfold Gaussian.M
  split <;> norm_num

theorem score_bound {S : Finset ℤ} {δ s : ℝ} {K : ℤ → ℤ → ℝ}
    (hn : 0 ≤ δ) (sp : 0 < s)
    (kn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y)
    (km : ∀ x ∈ S, ∀ y ∈ S, s*K x y ≤ 2)
    (ks : ∀ x ∈ S, δ*(∑ y ∈ S,K x y) ≤ 1)
    (h : ℕ) : δ*s*mean S (Gaussian.score S K h) h ≤ 4*(bin S h).card := by
  unfold mean
  rw [mul_sum]
  calc
    _ ≤ ∑ _p ∈ bin S h, (4:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have uv := full_bound hn kn km ks hu hv h
      have vu := full_bound hn kn km ks hv hu h
      unfold Gaussian.score
      split_ifs
      · linarith only [uv,vu]
      · apply le_trans _ uv
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn sp.le)
        linarith only [full_nonnegative kn hu hv h]
    _ = 4 * (bin S h).card := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- Eliminating the score gives the product bound without dividing by a count. -/
theorem contrast_lower {S : Finset ℤ} {δ s v : ℝ} {h : ℕ} {K : ℤ → ℤ → ℝ}
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (sp : 0 < s)
    (inv : Gaussian.Inv S δ K) (opt : Optimal S δ h v)
    (kn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y)
    (km : ∀ x ∈ S, ∀ y ∈ S, s*K x y ≤ 2)
    (ks : ∀ x ∈ S, δ*(∑ y ∈ S,K x y) ≤ 1) :
    δ*s ≤ 4*(bin S h).card*v := by
  have a := mul_le_mul_of_nonneg_left (inverse_test hn hu inv opt) (mul_nonneg hn sp.le)
  have b := mul_le_mul_of_nonneg_right (score_bound hn sp kn km ks h) (optimal_pos hn hu opt).le
  linarith only [a,b]

#print axioms contrast_lower
#print axioms inverse_test
#print axioms score_bound
end MAExtra

