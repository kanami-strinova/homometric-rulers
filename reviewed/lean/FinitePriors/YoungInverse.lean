import YoungBounds
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

lemma extend_linear (f : ℕ → Wave b) (w : ℕ → ℝ) (r n : ℕ) (a : State b) :
    run grow (fun y => ∑ i ∈ range r, w i * f i y) n a =
      ∑ i ∈ range r, w i * run grow (f i) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [run,grow,ih,ite_sum_zero,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp

lemma scale (m h : ℕ) (a : State b) :
    count h a * coeffRow m h a = ∑ j ∈ range (h+1), coeff h j * pref m h j a := by
  rw [coeffRow,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  by_cases z : count h a = 0
  · have e := prefix_mass m h j (Nat.le_of_lt_succ (mem_range.mp hj)) a
    rw [z,show pref m h j a = 0 by linarith [e.1,e.2]]
    simp
  · rw [mul_left_comm,mul_div_cancel₀ _ z]

lemma extend_coeff (m h k : ℕ) (hk : h ≤ k) (a : State b) :
    run grow (fun y => count h y * coeffRow m h y) (k-h) a =
      ∑ j ∈ range (h+1), coeff h j * pref m k j a := by
  simp_rw [scale]
  rw [extend_linear (pref m h) (coeff h)]
  refine sum_congr rfl ?_
  intro j hj
  have jh := mem_range.mp hj
  rw [pref,count_split,show h-j+(k-h)=k-j by omega]
  rfl

/-- The binomial translation identity with the uniform growth-path law,
    without any probabilistic assumptions about the prefix distribution. -/
theorem inversion (m k : ℕ) (a : State b) :
    (∑ h ∈ range (k+1), (k.choose h : ℝ) *
      run grow (fun y => count h y * coeffRow m h y) (k-h) a) =
      if short m a then count k a else 0 := by
  calc
    _ = ∑ h ∈ range (k+1), (k.choose h : ℝ) *
        ∑ j ∈ range (h+1), coeff h j * pref m k j a := by
      exact sum_congr rfl fun h hh => by rw [extend_coeff _ _ _ (Nat.le_of_lt_succ (mem_range.mp hh))]
    _ = pref m k k a := binomial_inversion k (fun j => pref m k j a)
    _ = _ := by rw [pref,Nat.sub_self,run]

theorem filter (m : ℕ) (lam : Fin b → ℕ) (mono : Antitone lam) :
    let k := area lam
    (∑ h ∈ range (k+1), (k.choose h : ℝ) *
      (run grow (fun y => count h y * coeffRow m h y) (k-h) (state lam) /
        count k (state lam))) =
      if ∀ i : Fin b, m ≤ i.val → lam i = 0 then 1 else 0 := by
  intro k
  have short_iff : short m (state lam) ↔ ∀ i : Fin b, m ≤ i.val → lam i = 0 := by
    simp [short,state_add]
  have pos : count k (state lam) ≠ 0 := (count_pos lam mono).ne'
  simp only [div_eq_mul_inv, ←mul_assoc, ←sum_mul]
  rw [inversion,short_iff]
  split
  · exact mul_inv_cancel₀ pos
  · simp

end PriorCheck.Walk
#print axioms PriorCheck.Walk.filter
