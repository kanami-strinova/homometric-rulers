import YoungDurfee
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

lemma extend_le (f g : Wave b) (h : ∀ x, f x ≤ g x) (n : ℕ) (a : State b) :
    run grow f n a ≤ run grow g n a := by
  induction n generalizing a with
  | zero => exact h a
  | succ n ih =>
    rw [run,run,grow,grow]
    apply sum_le_sum
    intro i _
    split
    · exact ih _
    · exact le_rfl

lemma extend_nonneg (f : Wave b) (h : ∀ x, 0 ≤ f x) (n : ℕ) (a : State b) :
    0 ≤ run grow f n a := by
  induction n generalizing a with
  | zero => exact h a
  | succ n ih =>
    rw [run,grow]
    apply sum_nonneg
    intro i _
    split
    · exact ih _
    · exact le_rfl

lemma count_nn (n : ℕ) (a : State b) : 0 ≤ count n a := by
  exact extend_nonneg _ (fun x => by unfold empty; split <;> norm_num) _ _

lemma count_split (f : Wave b) (j n : ℕ) :
    run grow (run grow f j) n = run grow f (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,←Nat.add_assoc,run]

lemma remove (lam : Fin b → ℕ) (mono : Antitone lam) (pos : 0 < area lam) :
    ∃ i : Fin b, ∃ mu : Fin b → ℕ, Antitone mu ∧
    area lam = area mu + 1 ∧ down (state lam) i = state mu := by
  let s := univ.filter fun i => 0 < lam i
  have ne : s.Nonempty := by
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, lam i) ≠ 0 from pos.ne')
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero nz⟩⟩
  let i := s.max' ne
  have t : 0 < lam i := (mem_filter.mp (s.max'_mem ne)).2
  let mu := fun j => lam j - if i = j then 1 else 0
  refine ⟨i,mu,?_,?_,?_⟩
  · intro j k jk
    have := mono jk
    have h : i = j → i ≠ k → lam k = 0 := by
      intro e neq
      by_contra bad
      have u : k ≤ i := s.le_max' _ (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero bad⟩)
      omega
    unfold mu
    split_ifs <;> omega
  · have de (j) : lam j = mu j + if i = j then 1 else 0 := by
      unfold mu; split
      · next eq => subst j;omega
      · simp
    unfold area
    conv_lhs => arg 2; ext j; rw [de j]
    simp [sum_add_distrib]
  · ext j
    rw [down,state_add,state_add]
    unfold mu
    by_cases e : i = j
    · subst j; simp;omega
    · simp [e]

lemma count_pos (lam : Fin b → ℕ) (mono : Antitone lam) :
    0 < count (area lam) (state lam) := by
  generalize eq : area lam = h
  induction h generalizing lam with
  | zero =>
    have e : state lam = start b := by
      ext i
      have l : lam i ≤ area lam := single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [state_add, show lam i = 0 by omega]
      simp
    simp [e,count,run,empty]
  | succ h ih =>
    obtain ⟨i,mu,md,sz,ev⟩ := remove lam mono (by omega)
    rw [show count (h+1) (b:=b) = grow (count h) from rfl,grow]
    apply lt_of_lt_of_le _ (single_le_sum (a := i) (fun j _ => ?_) (mem_univ i))
    · rw [ev,if_pos (state_strict mu md)]
      exact ih mu md (by omega)
    · split
      · exact count_nn _ _
      · exact le_rfl

lemma prefix_mass (m h j : ℕ) (jh : j ≤ h) (a : State b) :
    0 ≤ pref m h j a ∧ pref m h j a ≤ count h a := by
  constructor
  · exact extend_nonneg _ (fun x => by split; exact count_nn _ _;exact le_rfl) _ _
  · calc
      _ ≤ run grow (count j) (h-j) a := by
        apply extend_le
        intro x
        split
        · exact le_rfl
        · exact count_nn _ _
      _ = _ := by unfold count; rw [count_split,Nat.add_sub_of_le jh]

lemma coeff_bound (m h : ℕ) (a : State b) : |coeffRow m h a| ≤ 2^h := by
  rw [coeffRow,←choose_total]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have p := prefix_mass m h j (Nat.le_of_lt_succ (mem_range.mp hj)) a
  have d : pref m h j a / count h a ≤ 1 := div_le_one_of_le₀ p.2 (count_nn _ _)
  rw [abs_mul,abs_of_nonneg (div_nonneg p.1 (count_nn _ _)), coeff,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ h.choose j)]
  exact mul_le_of_le_one_right (by positivity) d

theorem coeff_factor {m k r : ℕ} (lam : Fin b → ℕ) (hr : r ≤ area lam)
    (hk : area lam ≤ k) :
    |cRow m lam * (area lam).choose r * k.choose (area lam)| ≤ 8^k := by
  have h2 : (2:ℝ)^area lam ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (area lam).choose r),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ k.choose (area lam))]
  calc
    _ ≤ (2:ℝ)^k * 2^k * 2^k := by
      exact mul_le_mul (mul_le_mul ((coeff_bound _ _ _).trans h2)
        ((choose_bound hr).trans h2) (by positivity) (by positivity))
        (choose_bound hk) (by positivity) (by positivity)
    _ = 8^k := by rw [← mul_pow, ← mul_pow]; norm_num

end PriorCheck.Walk
#print axioms PriorCheck.Walk.count_pos
#print axioms PriorCheck.Walk.coeff_factor
