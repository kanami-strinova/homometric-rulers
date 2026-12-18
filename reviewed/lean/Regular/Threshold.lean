import Switch
open Finset
noncomputable section
namespace SRGAudit

variable {I X L : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [AddCommGroup L] [Fintype L] [DecidableEq L]

open Classical in
def copies (A : I → I → ℕ) (B : X → X → ℕ) :=
  (univ.filter (fun f : I → X => Function.Injective f ∧ parity A f = B)).card

theorem one_switch (w : Pairing L) {π : X → X → L} {a b : X} {A : I → I → ℕ}
    {B : X → X → ℕ} {k : ℕ}
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (diag : ∀ x, B x x = 0)
    (lock : Locked π a b B k) (size : Fintype.card I ≤ k)
    (ok : ∀ x, (∑ y, B x y • π x y) = 0) (edge : B a b = 1) :
    moment w π (fun _ _ => 1) A - moment w π (flip (fun _ _ => 1) a b) A =
    if Fintype.card I = k then 2 * (Fintype.card L : ℤ)^k * copies A B else 0 := by
  classical
  rw [switch w _ sym loop small diag lock size ok edge]
  by_cases he : Fintype.card I = k
  · simp [he,phase,copies,sum_boole]
  · simp [he]

theorem smaller (w : Pairing L) {π : X → X → L} {a b : X} {A : I → I → ℕ}
    {B : X → X → ℕ} {k : ℕ} (s : X → X → ℤ)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (diag : ∀ x, B x x = 0)
    (lock : Locked π a b B k) (size : Fintype.card I < k)
    (ok : ∀ x, (∑ y, B x y • π x y) = 0) (edge : B a b = 1) :
    moment w π s A = moment w π (flip s a b) A := by
  apply sub_eq_zero.mp
  rw [switch w _ sym loop small diag lock size.le ok edge]
  simp [size.ne]

theorem copies_pos_iff (A : I → I → ℕ) (B : X → X → ℕ) :
    0 < copies A B ↔ ∃ f : I → X, Function.Injective f ∧ parity A f = B := by
  classical
  simp [copies,card_pos,Finset.Nonempty]

/- For a fixed injection, projected parity recovers every entry on the source. -/
omit [DecidableEq I] [Fintype X] in
theorem entry_iff {A : I → I → ℕ} {B : X → X → ℕ} (f : I → X)
    (h : Function.Injective f) (hA : ∀ i j, A i j < 2)
    (hp : parity A f = B) (i j : I) :
    A i j = B (f i) (f j) := by
  rw [← hp, pull_parity A hA f h]

end SRGAudit
