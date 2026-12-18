import Threshold
open Finset
noncomputable section
namespace SRGAudit
variable {I X L M : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [AddCommGroup L] [Fintype L] [DecidableEq L]

def signs (a b : M → X) : List M → X → X → ℤ
  | [] => fun _ _ => 1
  | i :: ms => flip (signs a b ms) (a i) (b i)

omit [DecidableEq I] [Fintype X] in
lemma quiet_phase (a b : M → X) (A : I → I → ℕ) (f : I → X) (ms : List M)
    (hz : ∀ j ∈ ms, parity A f (a j) (b j) = 0) :
    phase A (signs a b ms) f = 1 := by
  induction ms with
  | nil => simp [signs,phase]
  | cons i ms ih =>
    have rest : ∀ j ∈ ms, parity A f (a j) (b j) = 0 :=
      fun j hj => hz j (List.mem_cons_of_mem i hj)
    have h := hz i (List.mem_cons_self ..)
    unfold parity at h
    simp [signs, flip_phase, ih rest, sign_of_parity,h]

structure Family (π : X → X → L) (a b : M → X) (B : M → X → X → ℕ) (k : ℕ) : Prop where
  diag : ∀ i x, B i x x = 0
  lock : ∀ i, Locked π (a i) (b i) (B i) k
  ok : ∀ i x, (∑ y, B i x y • π x y) = 0
  edge : ∀ i, B i (a i) (b i) = 1
  separate : ∀ i j, i ≠ j → B i (a j) (b j) = 0

variable {π : X → X → L} {a b : M → X} {A : I → I → ℕ}
    {B : M → X → X → ℕ} {k : ℕ}
open Classical in
theorem many (w : Pairing L)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (F : Family π a b B k)
    (size : Fintype.card I ≤ k) (ms : List M) (distinct : ms.Nodup) :
    moment w π (fun _ _ => 1) A - moment w π (signs a b ms) A =
      if Fintype.card I = k then
        2 * (Fintype.card L : ℤ)^k * (ms.map fun i => (copies A (B i) : ℤ)).sum
      else 0 := by
  induction ms with
  | nil => simp [signs]
  | cons i ms ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    rw [signs, ← sub_add_sub_cancel _ (moment w π (signs a b ms) A) _, ih nd,
      switch w _ sym loop small (F.diag i) (F.lock i) size (F.ok i) (F.edge i)]
    by_cases eq : Fintype.card I = k
    · have hh : (∑ f : I → X,
          if Function.Injective f ∧ parity A f = B i then phase A (signs a b ms) f else 0)
          = (copies A (B i) : ℤ) := by
        unfold copies
        rw [← sum_boole]
        apply sum_congr rfl
        intro f _
        split
        · next h =>
            apply quiet_phase
            intro j hj
            rw [h.2]
            exact F.separate i j (fun e => fresh (e.symm ▸ hj))
        · rfl
      simp only [eq, if_true, true_and, hh, List.map_cons, List.sum_cons]
      ring
    · simp [eq]

/-- Take the difference of two subsets of switches. Common entries cancel.
    The first graph has the negative-direction marks flipped. -/
theorem signed_many (w : Pairing L)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (F : Family π a b B k)
    (size : Fintype.card I ≤ k) (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup) :
    moment w π (signs a b neg) A - moment w π (signs a b pos) A =
      if Fintype.card I = k then
        2 * (Fintype.card L : ℤ)^k * ((pos.map fun i => (copies A (B i) : ℤ)).sum
          - (neg.map fun i => (copies A (B i) : ℤ)).sum)
      else 0 := by
  have e := congrArg₂ (fun x y : ℤ => x-y)
    (many w sym loop small F size pos hp) (many w sym loop small F size neg hn)
  dsimp at e
  by_cases h : Fintype.card I = k <;> simp only [h, if_true, if_false, mul_sub] at e ⊢ <;> linarith
end SRGAudit
