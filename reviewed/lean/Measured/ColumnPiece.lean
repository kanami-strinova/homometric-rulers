import SwapSupport
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape

variable {U V I J : Type} [Fintype I] [Fintype J] {n k j b d a B : ℕ}
    {L R t A₀ : ℝ} {A : I → J → ℝ} {y : J → ℝ}
    {P : (I → J → ℝ) → I → J → ℝ} {Q : (I → ℝ) → I → ℝ}
    {sw : Action U J} {tw : Action V I}

lemma overlap_self (A : I → J → ℝ) (y : J → ℝ) (hq : finalOrthogonal Q) :
    overlap A y (Q (contract A y)) = energy (Q (contract A y)) := by
  let v := Q (contract A y)
  have h : (∑ i, v i * (contract A y i - v i)) = 0 := hq _
  simp only [mul_sub,sum_sub_distrib] at h
  unfold overlap energy
  simp only [←sum_mul]
  refine Eq.trans ?_ (sub_eq_zero.mp h |>.trans ?_)
  · exact sum_congr rfl fun i _ => mul_comm (contract A y i) (v i)
  · simp only [v,sq]

def rowBound (n k : ℕ) (R t : ℝ) (A : I → J → ℝ) :=
  k.factorial * massSq A ≤ R^2 * (t^2)^k * (n:ℝ)^k

/-- No assumed numerical branching inequalities. Slot actions on the
    two coordinate groups are arbitrary permutations. Their tensor
    realizations are provided separately. -/
structure ColumnData (n : ℕ) (mu xi nu : Fin b → ℕ) (R t : ℝ)
    (sw : Action U J) (tw : Action V I) (A : I → J → ℝ)
    (y : J → ℝ) (P : (I → J → ℝ) → I → J → ℝ) (Q : (I → ℝ) → I → ℝ) where
  width : ∀ i, nu i ≤ n/32
  input : massSq A ≤ R^2 * (t^2)^area xi * gram n xi
  orig : RowSum sw tw xi (P A)
  contracted : ColSum sw mu y
  free : ColSum tw nu (Q (contract (P A) y))

variable {D : Type} [Fintype D] [LinearOrder D]

theorem estimate (lam mu xi nu : Fin b → ℕ)
    (mono : Antitone lam) (sub : ∀ i, mu i ≤ lam i) (fits : ∀ i, lam i ≤ d)
    (eq : j + area mu = k) (xeq : area xi = k) (veq : area nu = j)
    (hm : n/32 ≤ b) (hd : n/32 ≤ d) (pos : 0 < area lam)
    (ha : a ≤ area lam) (hk : area lam ≤ k)
    {z : ℝ} (choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam)
    (nz : z ≠ 0) (x : D → ℝ) (large : 2 ≤ A₀) (bp : 1 ≤ B)
    (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ A₀/2) (trace : (∑ i, x i) ≤ (B*n:ℕ)*A₀)
    (hp : orthogonal P) (hq : finalOrthogonal Q)
    (proj : energy y ≤ dimension (row mu) (col mu) * schur (row mu) (col mu) x)
    (hl : 1 ≤ L) (hr : 0 ≤ R) (hn : 0 < n) (tiny : smallScale B A₀ L t)
    (inp : rowBound n k R t A ∨ Nonempty (ColumnData n mu xi nu R t sw tw A y P Q))
    {cost : ℝ} (value : (n:ℝ)^j * cost^2 =
    j.factorial * L^j * energy (block (z * (area lam).choose a * k.choose (area lam)) A y P Q)) :
    n/32 < k ∧ cost ≤ R*(1/8192:ℝ)^k := by
  have box (z : Cell mu) : col mu z < lam (row mu z) := z.2.isLt.trans_le (sub z.1)
  obtain ⟨support₀,rwgt,_⟩ := both_directions (A:=A) (j:=j)
    lam mono fits _ _ box hm hd pos ha hk (by rw [cell_card,eq]) choice nz x
    large bp nn small trace hp hq proj hl R t
  refine ⟨support₀,?_⟩
  have pass {u : ℝ} (su : u ≤ (1/8192:ℝ)^2) (num : 0 ≤ u)
      (e : (n:ℝ)^j * cost^2 ≤ (n:ℝ)^j * R^2 * u^k) : cost ≤ R*(1/8192:ℝ)^k := by
    rw [mul_assoc] at e
    exact magnitude hr su num (le_of_mul_le_mul_left e (by positivity))
  have l0 : 0 ≤ L := by linarith
  have a0 : 0 ≤ A₀ := by linarith
  rcases inp with first|remain
  · exact pass tiny.1 (by positivity) (value.trans_le (rwgt first))
  by_cases zero : overlap (P A) y (Q (contract (P A) y)) = 0
  · rw [overlap_self _ _ hq] at zero
    have emp (c : ℝ) : energy (block c A y P Q) = 0 := by
      simp only [energy,block,mul_pow,←mul_sum]
      exact mul_eq_zero_of_right _ zero
    rw [emp,mul_zero] at value
    have h : cost ^ 2 = 0 := (mul_eq_zero.mp value).resolve_left (by positivity)
    have e : cost = 0 := by nlinarith
    rw [e];positivity
  have second := Classical.choice remain
  have bd := support second.orig second.contracted second.free second.width zero
  rw [veq] at bd
  have coeff := second.input
  rw [xeq] at coeff
  have bound := general_estimate lam mu xi mono sub fits bd eq xeq hm hd pos ha hk choice
    nz x large bp nn small trace hp hq proj hl coeff
  exact pass tiny.2 (by positivity) (value.trans_le bound.2)

#print axioms estimate
end PriorCheck.Branch