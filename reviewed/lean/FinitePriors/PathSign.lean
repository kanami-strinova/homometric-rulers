import PathSupport
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

def unitSign (x y : ℤ) : ℝ := if x < y then -1 else if x = y then 0 else 1
lemma flipSign (x y : ℤ) : unitSign x y = -unitSign y x := by
  unfold unitSign
  split_ifs <;> first | omega | norm_num

def block (a : State b) (i j : Fin b) : ℝ :=
  if i < j then unitSign (a i) (a j) else 1

def weight (a : State b) : ℝ := ∏ i, ∏ j, block a i j

def consecutive (i j : Fin b) := i < j ∧ ∀ k, i < k → k < j → False
def alternating (f : Wave b) := ∀ i j : Fin b, consecutive i j →
  ∀ a, f (a ∘ Equiv.swap i j) = - f a

lemma split_two (i j : Fin b) (h : i ≠ j) (f : Fin b → ℝ) :
    (∏ k, f k) = f i * f j * ∏ k ∈ (univ.erase i).erase j, f k := by
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ i)]

lemma wt_alt : alternating (weight (b := b)) := by
  intro i j adj a
  let p := Equiv.swap i j
  let s := (univ.erase i).erase j
  have ij := adj.1
  have ne := ij.ne
  have unchanged (z : Fin b) (hz : z ∈ s) : p z = z := by
    exact Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hz).2).1 (mem_erase.mp hz).1
  have sep (z : Fin b) (hz : z ∈ s) : z < i ∨ j < z := by
    have h1 := (mem_erase.mp (mem_erase.mp hz).2).1
    have h2 := (mem_erase.mp hz).1
    exact by_contra fun n => adj.2 z (by omega) (by omega)
  have off (z : Fin b) (hz : z ∈ s) :
      (∏ k, block (a ∘ p) z k) = ∏ k, block a z k := by
    apply Fintype.prod_equiv p
    intro k
    have e : z < k ↔ z < p k := by
      by_cases u : k = i
      · subst k; simp [p]; have := sep z hz;omega
      by_cases v : k = j
      · subst k; simp [p]; have := sep z hz;omega
      rw [show p k = k from Equiv.swap_apply_of_ne_of_ne u v]
    simp only [block,Function.comp_apply,unchanged z hz,e]
  have on (z : Fin b) (hz : z ∈ s) :
      block (a ∘ p) i z * block (a ∘ p) j z = block a i z * block a j z := by
    have e : i < z ↔ j < z := by have := sep z hz;omega
    simp only [block,Function.comp_apply,unchanged z hz,e]
    simp [p,mul_comm]
  have main :
      (∏ k, block (a ∘ p) i k) * (∏ k, block (a ∘ p) j k) =
      - ((∏ k, block a i k) * (∏ k, block a j k)) := by
    rw [←prod_mul_distrib,←prod_mul_distrib,split_two i j ne,
      split_two i j ne (fun k => block a i k * block a j k),
      prod_congr (s₁ := s) rfl on]
    simp [block,p,ij,not_lt_of_ge ij.le,flipSign (a j) (a i),s]
  unfold weight
  rw [split_two i j ne,split_two i j ne (fun z => ∏ k, block a z k),
      prod_congr (s₁ := s) rfl off,main,neg_mul]

def holds (a : State b) := ∀ k : Fin b, ∃ i, a i = k.val
def seed (a : State b) : ℝ := if holds a then weight a else 0

lemma seed_alt : alternating (seed (b := b)) := by
  intro i j h a
  have e : holds (a ∘ Equiv.swap i j) ↔ holds a := by
    constructor
    · intro x k
      obtain ⟨z,hz⟩ := x k
      exact ⟨_,hz⟩
    · intro x k
      obtain ⟨z,hz⟩ := x k
      exact ⟨Equiv.swap i j z,by simp [hz]⟩
  simp [seed,e,wt_alt i j h a]
  split <;> simp

end PriorCheck.Walk
