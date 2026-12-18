import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Endpoint lemma for normalized integer sets. Distances are counted directly
by multiplying 0/1 marks at positions i and i+h, with i+h at most D. -/

open Finset
namespace ThreeLag

def mark (A : Finset ℕ) (i : ℕ) : ℤ := if i ∈ A then 1 else 0

def Normal (A : Finset ℕ) (D : ℕ) : Prop :=
  0 ∈ A ∧ D ∈ A ∧ ∀ i ∈ A, i ≤ D

def count (A : Finset ℕ) (D h : ℕ) : ℤ :=
  ∑ i ∈ range (D-h+1), mark A i * mark A (i+h)

def ends (A : Finset ℕ) (D h : ℕ) : ℤ := mark A h + mark A (D-h)

def Homo (A B : Finset ℕ) (D : ℕ) : Prop :=
  ∀ h ≤ D, count A D h = count B D h

def Congruent (A B : Finset ℕ) (D : ℕ) : Prop :=
  (∀ i ≤ D, mark A i = mark B i) ∨ (∀ i ≤ D, mark A i = mark B (D-i))

theorem reflect_sum (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (n+1), f (n-i) = ∑ i ∈ range (n+1), f i := by
  refine sum_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro i hi; simp only [mem_range] at *; omega

variable {D : ℕ} {A B : Finset ℕ}

/-- The coefficient of (P_A - P_B)(P_A - P_B*) in every degree through D
vanishes. This uses only autocorrelations and equality of the endpoint counts. -/
theorem product_zero (hm : Homo A B D) (he : ∀ i ≤ D, ends A D i = ends B D i)
    (k : ℕ) (hk : k ≤ D) :
    ∑ i ∈ range (k+1), (mark A i - mark B i) *
      (mark A (k-i) - mark B (D-(k-i))) = 0 := by
  have swap : ∑ i ∈ range (k+1), mark B i * mark A (k-i) =
      ∑ i ∈ range (k+1), mark A i * mark B (k-i) := by
    rw [← reflect_sum k (fun i => mark A i * mark B (k-i))]
    apply sum_congr rfl
    intro i hi
    rw [show k - (k-i) = i by simp only [mem_range] at hi; omega, mul_comm]
  calc
    _ = ∑ i ∈ range (k+1), (mark A i * mark B (k-i) - mark B i * mark A (k-i)
         + (mark B i * mark B (i+(D-k)) - mark A i * mark A (i+(D-k)))) := by
        apply sum_congr rfl
        intro i hi
        simp only [mem_range] at hi
        have eq := he (k-i) (by omega)
        unfold ends at eq
        rw [show i+(D-k) = D-(k-i) by omega]
        rw [show mark A (k-i) = mark B (k-i) + mark B (D-(k-i)) -
             mark A (D-(k-i)) by omega]
        ring
    _ = 0 := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, swap, sub_self, zero_add]
        have eq := hm (D-k) (by omega)
        unfold count at eq
        rw [show D-(D-k)=k by omega] at eq
        exact sub_eq_zero.mpr eq.symm

/-- Endpoint recovery up to reversal. The first nonzero coefficient of each
factor would give a nonzero coefficient of their product in degree at most D. -/
theorem recovery (hm : Homo A B D) (he : ∀ i ≤ D, ends A D i = ends B D i) :
    Congruent A B D := by
  classical
  by_contra hc
  unfold Congruent at hc
  have a : ∃ i, i ≤ D ∧ mark A i ≠ mark B i := by
    by_contra h
    exact hc (.inl fun i hi => Classical.byContradiction fun e => h ⟨i,hi,e⟩)
  have b : ∃ j, j ≤ D ∧ mark A j ≠ mark B (D-j) := by
    by_contra h
    exact hc (.inr fun j hj => Classical.byContradiction fun e => h ⟨j,hj,e⟩)
  let u := Nat.find a
  let v := Nat.find b
  obtain ⟨hu,hau⟩ : u ≤ D ∧ mark A u ≠ mark B u := Nat.find_spec a
  obtain ⟨hv,hbv⟩ : v ≤ D ∧ mark A v ≠ mark B (D-v) := Nat.find_spec b
  have u' : u ≤ D-u := by
    apply Nat.find_min' a
    have eq := he u hu
    unfold ends at eq
    exact ⟨by omega, by omega⟩
  have v' : v ≤ D-v := by
    apply Nat.find_min' b
    have eq := he v hv
    unfold ends at eq
    rw [show D-(D-v)=v by omega]
    exact ⟨by omega, by omega⟩
  have eq := product_zero hm he (u+v) (by omega)
  rw [sum_eq_single u, show u+v-u=v by omega] at eq
  · exact mul_ne_zero (sub_ne_zero.mpr hau) (sub_ne_zero.mpr hbv) eq
  · intro i hi hne
    simp only [mem_range] at hi
    rcases lt_or_gt_of_ne hne with h|h
    · have e : mark A i = mark B i := by
        by_contra hn
        exact Nat.find_min a h ⟨by omega, hn⟩
      rw [e, sub_self, zero_mul]
    · have e : mark A (u+v-i) = mark B (D-(u+v-i)) := by
        by_contra hn
        exact Nat.find_min b (show u+v-i < v by omega) ⟨by omega, hn⟩
      rw [e, sub_self, mul_zero]
  · simp only [mem_range]; omega

theorem total_ends (A : Finset ℕ) (D : ℕ) :
    ∑ i ∈ range (D+1), ends A D i = count A D 0 + count A D 0 := by
  have sq : ∀ i, mark A i * mark A i = mark A i := by
    intro i
    unfold mark
    split <;> simp
  simp only [ends, count, Nat.sub_zero, Nat.add_zero, sq, sum_add_distrib, reflect_sum]

theorem long_lag (ha : Normal A D) (hb : Normal B D)
    (hm : Homo A B D) (hc : ¬Congruent A B D) :
    ∃ h, D ≤ 2*h ∧ h < D ∧ ends A D h < ends B D h := by
  have ex : ∃ i, i ≤ D ∧ ends A D i < ends B D i := by
    by_contra hn
    have hge : ∀ i ≤ D, ends B D i ≤ ends A D i :=
      fun i hi => le_of_not_gt fun h => hn ⟨i,hi,h⟩
    apply hc
    apply recovery hm
    intro i hi
    apply le_antisymm _ (hge i hi)
    by_contra hh
    have lt : ∑ j ∈ range (D+1), ends B D j < ∑ j ∈ range (D+1), ends A D j :=
      sum_lt_sum (fun j hj => hge j (Nat.le_of_lt_succ (mem_range.mp hj)))
        ⟨i,mem_range.mpr (by omega), lt_of_not_ge hh⟩
    rw [total_ends, total_ends, hm 0 (Nat.zero_le D)] at lt
    exact (lt_irrefl _ lt)
  obtain ⟨i, hi, lt⟩ := ex
  have zero : i ≠ 0 := by
    rintro rfl
    simp [ends,mark,ha.1,hb.1,ha.2.1,hb.2.1] at lt
  have top : i ≠ D := by
    rintro rfl
    simp [ends,mark,ha.1,hb.1,ha.2.1,hb.2.1] at lt
  by_cases h : D ≤ 2*i
  · exact ⟨i,h,by omega,lt⟩
  refine ⟨D-i,by omega,by omega,?_⟩
  unfold ends at *
  rw [show D-(D-i)=i by omega]
  omega

theorem both_directions (ha : Normal A D) (hb : Normal B D)
    (hm : Homo A B D) (hc : ¬Congruent A B D) :
    (∃ h, D ≤ 2*h ∧ h < D ∧ ends A D h < ends B D h) ∧
    (∃ h, D ≤ 2*h ∧ h < D ∧ ends B D h < ends A D h) := by
  refine ⟨long_lag ha hb hm hc, long_lag hb ha (fun i hi => (hm i hi).symm) ?_⟩
  rintro (h | h)
  · exact hc (.inl fun i hi => (h i hi).symm)
  apply hc
  right
  intro i hi
  have eq := h (D-i) (by omega)
  rw [show D-(D-i)=i by omega] at eq
  exact eq.symm

#print axioms recovery
#print axioms both_directions
end ThreeLag

