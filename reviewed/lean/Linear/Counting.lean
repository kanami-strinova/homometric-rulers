import SeparationCode
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
open Finset
noncomputable section
namespace LinearCode

/-- For each hypothesis, the noise labels inject into the common data alphabet.
Every transcript can be good for at most one hypothesis and one noise sequence.
Counting good pairs gives a minimax lower bound directly. -/
theorem count_risk {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (n : ℕ) (obs : A → B → A) (inj : ∀ a, Function.Injective (obs a))
    (risk : A → (Fin n → A) → ℝ) (nn : ∀ a y, 0 ≤ risk a y)
    (r : ℝ) (hr : 0 ≤ r)
    (unique : ∀ a a' y, risk a y < r → risk a' y < r → a = a')
    (size : 2 * Fintype.card A ^ n ≤ Fintype.card A * Fintype.card B ^ n) :
    ∃ a, r / 2 ≤ (∑ z : Fin n → B, risk a (fun i => obs a (z i))) /
      (Fintype.card B : ℝ) ^ n := by
  classical
  let Ω := (univ : Finset A) ×ˢ (univ : Finset (Fin n → B))
  let out : A × (Fin n → B) → Fin n → A := fun p i => obs p.1 (p.2 i)
  let loss := fun p : A × (Fin n → B) => risk p.1 (out p)
  let good := fun p => loss p < r
  have bound : (Ω.filter good).card ≤ Fintype.card A ^ n := by
    have u : (Ω.filter good).card ≤ (univ : Finset (Fin n → A)).card := by
      apply card_le_card_of_injOn out (fun _ _ => mem_univ _)
      rintro ⟨a,z⟩ h ⟨a',z'⟩ h' e
      have h₁ : risk a (out (a,z)) < r := (mem_filter.mp h).2
      have h₂ : risk a' (out (a',z')) < r := (mem_filter.mp h').2
      rw [e] at h₁
      obtain rfl := unique _ _ _ h₁ h₂
      exact Prod.ext rfl (funext (fun i => inj a (congrFun e i)))
    simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using u
  have card : Ω.card = Fintype.card A * Fintype.card B ^ n := by
    simp [Ω,Fintype.card_fun]
  have half : Ω.card ≤ 2 * (Ω.filter fun p => ¬good p).card := by
    have t := filter_card_add_filter_neg_card_eq_card (s:=Ω) good
    omega
  have realHalf : (Ω.card : ℝ) ≤ 2 * (Ω.filter fun p => ¬good p).card := by
    exact_mod_cast half
  have hsum : (Ω.card:ℝ) * (r/2) ≤ ∑ p ∈ Ω, loss p := by
    calc
      _ ≤ ∑ _p ∈ Ω.filter (fun p => ¬good p), r := by
        rw [sum_const,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right realHalf hr]
      _ ≤ ∑ p ∈ Ω.filter (fun p => ¬good p), loss p := by
        exact sum_le_sum (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => nn _ _)
  rw [card, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_comm ((_ : ℝ)^n) _, sum_product] at hsum
  let s := fun a => ∑ z : Fin n → B, risk a (fun i => obs a (z i))
  have large : (∑ _a : A, r/2 * (Fintype.card B:ℝ)^n) ≤ ∑ a : A, s a := by
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact hsum
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty large
  have pos : 0 < (Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨a,(le_div_iff₀ (pow_pos pos n)).mpr ha⟩

#print axioms count_risk
end LinearCode
