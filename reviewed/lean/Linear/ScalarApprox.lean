import ScalarFlip
open Finset Classical
noncomputable section
namespace LinearCode.Gauss.Approx

/-- Mixed moments of a sample and its one-sign reflection have the same
    leading term as pure moments. Odd mixed moments need only stay bounded. -/
lemma limits (d : ℕ) (h : ∀ i ≤ d, Tends (fun n => moment n i) (scalar i))
    (j k : ℕ) (le : j+k ≤ d) :
    Tends (fun n => mix n j k) (scalar (j+k)) ∧
    (j+k < d → ∃ t, Tends (fun n => oddMix n j k) t) := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.add_zero,mix_zero,odd_zero]
    exact ⟨h _ le,fun lt => ⟨_,h (j+1) lt⟩⟩
  | succ k ih =>
    have sm := ih j (by omega)
    have bg := ih (j+1) (by omega)
    obtain ⟨t,ht⟩ := sm.2 (by omega)
    constructor
    · have u : Tends (fun n => step n ^ 2) 0 := by
        simpa only [step,pow_two,mul_zero] using Tends.invstep.mul Tends.invstep
      have e := bg.1.add (((Tends.const (-2)).mul u).mul ht)
      simpa only [mix_step,show j+1+k=j+(k+1) by omega,mul_zero,zero_mul,add_zero] using e
    · intro lt
      obtain ⟨b,hb⟩ := bg.2 (by omega)
      refine ⟨b+(-2)*scalar (j+k),?_⟩
      have eq (n : ℕ) : oddMix n j (k+1) = oddMix n (j+1) k + -2*mix n j k := by
        rw [odd_step];ring
      simp_rw [eq]
      exact hb.add ((Tends.const (-2)).mul sm.1)

/-- Move one power at a time across the reflected pair, recovering the
    Gaussian integration-by-parts coefficient in the limit. -/
lemma telescope (d : ℕ) (h : ∀ i ≤ d, Tends (fun n => moment n i) (scalar i))
    (j k : ℕ) (eq : j+k = d+1) :
    Tends (fun n => oddMix n j k + moment n (d+2)) (2*(j:ℝ)*scalar d) := by
  induction j generalizing k with
  | zero =>
    have e : k = d+1 := by omega
    simpa only [e,odd_swap,neg_add_cancel,Nat.cast_zero,mul_zero,zero_mul] using Tends.const 0
  | succ j ih =>
    have e : j+k = d := by omega
    have t := (limits d h j k (by omega)).1
    rw [e] at t
    have u := (ih (k+1) (by omega)).add ((Tends.const 2).mul t)
    convert u using 1
    · funext n; rw [odd_step];ring
    · rw [Nat.cast_succ];ring

lemma moment_zero (n : ℕ) : moment n 0 = 1 := by
  have hn : (Fintype.card (Sample n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=Sample n)).ne'
  simp [moment,A,hn]

lemma moment_one (n : ℕ) : moment n 1 = 0 := by
  have h := odd_swap n 0
  rw [odd_zero] at h
  linarith

theorem raw_moments (k : ℕ) : Tends (fun n => moment n k) (scalar k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa only [moment_zero,scalar] using Tends.const 1
    | 1 => simpa only [moment_one,scalar] using Tends.const 0
    | d+2 =>
      have t := telescope d (fun i le => ih i (by omega)) (d+1) 0 rfl
      have u := (Tends.const (1/2)).mul t
      convert u using 1
      · funext n;rw [odd_zero];ring
      · rw [scalar,Nat.cast_add,Nat.cast_one];ring

theorem moments (k : ℕ) : Tends (fun n => A n (fun x => x^k)) (scalar k) := raw_moments k

#print axioms moments
end LinearCode.Gauss.Approx
