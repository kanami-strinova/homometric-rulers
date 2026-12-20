import TraceFrame
open Finset Classical Matrix
open scoped InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot
variable {I K L : Type} [Fintype I] [DecidableEq I] [Fintype L]
variable {X : L → Mx I} {d : K → ℕ} {w : K → L → ℝ}

lemma floor_bound {n N : ℕ} (hn : 256 ≤ n) (block : n ≤ 4*N) :
    9*(n:ℝ)/100 ≤ ((N/2:ℕ):ℝ) - (n/32:ℕ) := by
  have u : 9*n + (n/32)*100 ≤ N/2 * 100 := by omega
  have v : 9*(n:ℝ) + ((n/32:ℕ):ℝ)*100 ≤ ((N/2:ℕ):ℝ)*100 := by exact_mod_cast u
  linarith

lemma inverse_floor {n N : ℕ} (hn : 256 ≤ n) (block : n ≤ 4*N) (j : ℕ) :
    (j.factorial:ℝ) / (((N/2:ℕ):ℝ) - (n/32:ℕ))^j * (9:ℝ)^j ≤
      j.factorial * (100/(n:ℝ))^j := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := floor_bound hn block
  have h2 : 0 < ((N/2:ℕ):ℝ) - (n/32:ℕ) := lt_of_lt_of_le (by positivity) h1
  rw [div_mul_eq_mul_div, mul_div_assoc, ←div_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ h2 h).mpr (by linarith)) _

#print axioms inverse_floor
end PriorCheck.TraceGram
