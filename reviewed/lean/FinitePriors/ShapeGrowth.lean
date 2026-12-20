import ShapeSchur
import YoungFilter
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I D : Type} [Fintype I] [Fintype D] [LinearOrder D]
variable {n k l r b d a : ℕ}

theorem factorial_bound (x l : ℕ) : (x:ℝ)^l ≤ l.factorial * (2:ℝ)^(x+l) := by
  have q : x^l ≤ l.factorial * (x+l).choose l := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (Nat.le_succ x) l).trans (Nat.pow_succ_le_ascFactorial (x+1) l)
  have b := choose_bound (show l ≤ x+l by omega)
  exact le_trans (by exact_mod_cast q)
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (l.factorial:ℝ)))

theorem multiplicity_growth (f : ℕ) (size : f ≤ (2*r)^l)
    (stop : n*r ≤ 32*k) (lk : l ≤ k) :
    (n:ℝ)^l*f ≤ l.factorial * ((2:ℝ)^65)^k := by
  calc
    _ ≤ (((n*(2*r)):ℕ):ℝ)^l := by
      rw [Nat.cast_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity)
    _ ≤ _ := by
      rw [←pow_mul]
      apply le_trans (factorial_bound (n*(2*r)) l)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num)
        (by rw [show n * (2*r) = 2*(n*r) by ring]; omega)

theorem growth (lam : Fin b → ℕ) (mono : Antitone lam)
    (row : I → Fin b) (col : I → ℕ) (box : ∀ i, col i < lam (row i))
    (stop : n * side lam ≤ 32*k) (lk : Fintype.card I ≤ k)
    (x : D → ℝ) (nn : ∀ i, 0 ≤ x i) {A : ℝ} (pos : 1 ≤ A) (small : ∀ i, x i ≤ A/2)
    (B : ℕ) (trace : (∑ i, x i) ≤ (B*n:ℕ)*A) :
    schur row col x ≤ (A*2^(256*B))^k := by
  apply le_trans (schur_bound lam mono row col box x nn (by linarith : 0 < A) small _ trace)
  rw [mul_pow,←pow_mul]
  apply mul_le_mul (pow_le_pow_right₀ pos lk) _ (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num)
    (calc
      _ = 8*B*(n * side lam) := by ring
      _ ≤ 8*B*(32*k) := Nat.mul_le_mul_left _ stop
      _ = _ := by ring)

theorem both (lam : Fin b → ℕ) (mono : Antitone lam) (fits : ∀ i, lam i ≤ d)
    (row : I → Fin b) (col : I → ℕ) (box : ∀ i, col i < lam (row i))
    (hm : n/32 ≤ b) (hd : n/32 ≤ d) (pos : 0 < area lam)
    (ha : a ≤ area lam) (hk : area lam ≤ k) (lk : Fintype.card I ≤ k)
    {z : ℝ} (choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam)
    (nz : z ≠ 0) :
    let l := Fintype.card I
    |z * (area lam).choose a * k.choose (area lam)| ≤ 8^k ∧ n/32 < k ∧
    (n:ℝ)^l * (tableaux (fun i => (row i).val) col l).card ≤ l.factorial * ((2:ℝ)^65)^k ∧
    ∀ (x : D → ℝ) (A : ℝ) (B : ℕ), 1 ≤ A → (∀ i, 0 ≤ x i) → (∀ i, x i ≤ A/2) →
      (∑ i, x i) ≤ (B*n:ℕ)*A → schur row col x ≤ (A*2^(256*B))^k := by
  obtain ⟨coeff,_,stop,lower,nt⟩ := Walk.both_cutoffs (l:=Fintype.card I)
    lam mono fits row col box hm hd pos ha hk choice nz
  exact ⟨coeff,lower.trans_le hk,multiplicity_growth _ nt stop lk,
    fun x _ B p nn sm tr => growth lam mono row col box stop lk x nn p sm B tr⟩

#print axioms both
end PriorCheck.Shape
