import PathOps
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

def sector (c : ℤ) (a : State b) : Finset (Fin b) := univ.filter fun i => c ≤ a i
def piece (c : ℤ) (f : Wave b) (s : Finset (Fin b)) : Wave b :=
  fun a => if sector c a = s then f a else 0

lemma frozen (c : ℤ) (f : Wave b) (s : Finset (Fin b)) (j : ℕ) (a : State b)
    (h : run (move s) (piece c f s) j a ≠ 0) : sector c a = s := by
  induction j generalizing a with
  | zero =>
    by_contra e
    exact h (if_neg e)
  | succ j ih =>
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i ∈ s, run (move s) (piece c f s) j (down a i)) ≠ 0 from h)
    have e := ih _ hn
    rw [←e]
    ext k
    simp only [sector,mem_filter,mem_univ,true_and,down]
    split
    · next h =>
        subst k
        rw [←e] at hi
        have z := (mem_filter.mp hi).2
        simp [down] at z
        omega
    · simp

lemma split_walk (c : ℤ) (f : Wave b) (j : ℕ) (a : State b) :
    run (step c) f j a = ∑ s, run (move s) (piece c f s) j a := by
  induction j generalizing a with
  | zero => simp [run,piece]
  | succ j ih =>
    have aa (s : Finset (Fin b)) (g : Wave b) :
        move s g a = ∑ i, if i ∈ s then g (down a i) else 0 := by simp [move]
    simp only [run,step,ih,aa]
    rw [sum_comm (s := (univ : Finset (Finset (Fin b))))]
    refine sum_congr rfl ?_
    intro i _
    simp only [ite_sum_zero]
    refine sum_congr rfl ?_
    intro s _
    by_cases e : run (move s) (piece c f s) j (down a i) = 0
    · simp [e]
    have w := frozen c f s j (down a i) e
    have m : i ∈ s ↔ c < a i := by
      rw [← w]
      simp [sector, down]
      omega
    simp only [m]

lemma distribute (I : Type) [Fintype I] (f : I → Wave b) (j : ℕ) (a : State b) :
    run all (fun x => ∑ s, f s x) j a = ∑ s, run all (f s) j a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    simp only [run,all,ih]
    rw [sum_comm]

lemma split_alt (c : ℤ) (f : Wave b) (n : ℕ) (a : State b) :
    alt (step c) f n a = ∑ s, alt (move s) (piece c f s) n a := by
  unfold alt
  rw [sum_comm (s := univ) (t := range (n+1))]
  refine sum_congr rfl ?_
  intro j _
  rw [show run (step c) f j = fun x => ∑ s, run (move s) (piece c f s) j x from
    funext (split_walk c f j),distribute,mul_sum]

lemma persist (c : ℤ) (f : Wave b) (s : Finset (Fin b)) (n : ℕ) (a : State b)
    (h : alt (move s) (piece c f s) n a ≠ 0) :
    ∃ x, f x ≠ 0 ∧ sector c x = s ∧ ∀ i, c ≤ x i → x i = a i := by
  induction n generalizing a with
  | zero =>
    simp [alt,run,coeff,piece] at h
    exact ⟨a,h.2,h.1,fun _ _ => rfl⟩
  | succ n ih =>
    rw [alt_move,neg_ne_zero] at h
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x,hx,hs,he⟩ := ih _ hn
    refine ⟨x,hx,hs,?_⟩
    intro k hk
    have hk' : k ∈ s := hs ▸ mem_filter.mpr ⟨mem_univ _,hk⟩
    have ne : i ≠ k := fun e => (mem_compl.mp hi) (e.symm ▸ hk')
    simpa [down,ne] using he k hk

end PriorCheck.Walk
