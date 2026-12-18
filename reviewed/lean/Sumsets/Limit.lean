import Optimum
import Seed
import Mathlib.Data.Real.Archimedean
namespace Sumsets

noncomputable def ratio (N a : ℕ) : ℝ := (N : ℝ)/((a:ℝ)*(a:ℝ))

variable {a k t n N R c : ℕ} {ε : ℝ}

lemma ratio_le (h : N ≤ a*a) (ha : 0 < a) : ratio N a ≤ 1 := by
  unfold ratio
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

lemma approx (hn : N ≤ a*a) (ha : 0 < a) (hk : 0 < k)
    (hsmall : 2 * (c : ℝ) < ε * (k:ℝ)) (hg : k ≤ a*t + c)
    (hr : N * (t*t) ≤ R) : ratio N a - ε < ratio R k := by
  have hh : (k:ℝ) ≤ (a:ℝ)*↑t + ↑c := by exact_mod_cast hg
  have h : (k:ℝ)*↑k < ((a:ℝ)*↑t)^2 + ε*((k:ℝ)*↑k) := by
    have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ) by positivity)
    have h₂ := mul_lt_mul_of_pos_right hsmall (show 0 < (k:ℝ) by positivity)
    nlinarith [sq_nonneg ((k:ℝ)-↑a*↑t)]
  have hd : (N:ℝ) * (↑k*↑k) < (↑a * ↑a : ℝ) * (↑R + ε*(↑k*↑k)) := by
    have h₁ := mul_lt_mul_of_pos_left h (show 0 < (↑a * ↑a : ℝ) by positivity)
    have h₂ : (N:ℝ) - ↑a*↑a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hn)
    have h₃ : (↑N : ℝ) * (↑t*↑t) ≤ ↑R := by exact_mod_cast hr
    by_cases htk : (k:ℝ)*↑k ≤ ((a:ℝ)*↑t)^2
    · have hp : 0 < ε * ((k:ℝ)*↑k) := by
        rw [← mul_assoc]
        exact mul_pos (lt_of_le_of_lt (by positivity) hsmall) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left htk (show 0 ≤ (N:ℝ) by positivity),
        mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (↑a * ↑a : ℝ) by positivity),
        mul_pos (show 0 < (↑a * ↑a : ℝ) by positivity) hp]
    · have h₄ := mul_nonpos_of_nonpos_of_nonneg h₂ (sub_nonneg.mpr (not_le.mp htk).le)
      nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (↑a * ↑a : ℝ) by positivity)]
  unfold ratio
  rw [sub_lt_iff_lt_add, div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma cutoff (c : ℕ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, 2*(c:ℝ) < ε*(k:ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(c:ℝ)/ε)
  refine ⟨K,fun k hk => ?_⟩
  rw [mul_comm ε]
  exact (div_lt_iff₀ he).mp (hK.trans_le (by exact_mod_cast hk))

def scores (b : Bool) : Set ℝ := {x | ∃ n : ℕ, 2 ≤ n ∧ ratio (F b n) (n+1) = x}

noncomputable def L (b : Bool) : ℝ := sSup (scores b)
lemma sBound (b : Bool) : BddAbove (scores b) := by
  refine ⟨1,?_⟩
  rintro x ⟨m,_,rfl⟩
  exact ratio_le ((F_le b m).trans (by nlinarith)) (by omega)

lemma anchor (b : Bool) (hn : 2 ≤ n) : ratio (F b n) (n+1) ≤ L b :=
  le_csSup (sBound b) ⟨n,hn,rfl⟩

lemma convergence (b : Bool) (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, L b - ε < ratio (F b k) k ∧ ratio (F b k) k < L b + ε := by
  obtain ⟨r,⟨n,hn,rfl⟩,hr⟩ := exists_lt_of_lt_csSup
    (s:=(scores b)) (show (scores b).Nonempty from ⟨_,2,le_rfl,rfl⟩)
    (show L b - ε/2 < L b by linarith)
  obtain ⟨K₁,h₁⟩ := cutoff (2*(n+1)) (show 0 < ε/2 by linarith)
  obtain ⟨K₂,h₂⟩ := cutoff 1 he
  refine ⟨K₁+K₂+2*(n+1),fun k hk => ⟨?_,?_⟩⟩
  · let t := k/(n+1)-1
    have hq : 2 ≤ k/(n+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have e : (n+1)*(t+1) = (n+1)*(k/(n+1)) := by rw [show t+1=k/(n+1) by omega]
    have hu : (n+1)*(t+1) ≤ k := by rw [e]; exact Nat.mul_div_le _ _
    have hd := Nat.mod_add_div k (n+1)
    rw [← e, Nat.mul_add, Nat.mul_one] at hd
    have hmod := Nat.mod_lt k (show 0 < n+1 by omega)
    have hg : k ≤ (n+1)*t + 2*(n+1) := by omega
    have hv := approx (N:=F b n) ((F_le b n).trans (by nlinarith : n*n ≤ (n+1)*(n+1)))
      (by omega) (by omega : 0<k) (h₁ k (by omega)) hg (amplify b hn (by omega) hu)
    linarith
  · have hv := approx (a:=k) (t:=1) (F_le b k) (by omega) (by omega : 0 < k+1)
      (h₂ (k+1) (by omega)) (by omega) (by simp : F b k * (1*1) ≤ F b k)
    linarith [anchor b (n:=k) (by omega)]

#print axioms convergence
end Sumsets
