import Projection
open Finset
noncomputable section
namespace SRGAudit
variable {I X L : Type} [Fintype I] [Fintype X] [DecidableEq X]
variable [AddCommGroup L]

/-- Purely local certificate, no quantification over test graphs or host counts.
    Loops on P are ignored, since π x x = 0 and the anchor is off diagonal.
    A support through the anchor must exhaust all k vertices available. -/
def Locked (π : X → X → L) (a b : X) (B : X → X → ℕ) (k : ℕ) :=
  ∀ (S : Finset X) (P : X → X → ℕ), S.card ≤ k →
   (∀ x y, P x y = P y x) → (∀ x y, P x y < 2) →
   (∀ x y, x ∉ S → P x y = 0) → (∀ x, (∑ y, P x y • π x y) = 0) →
   P a b = 1 → S.card = k ∧ ∀ x y, x ≠ y → P x y = B x y

/-- A hit at or below threshold forces an injective fibre placement and the
    exact prescribed adjacency on X, including unused rows. -/
theorem hit_rigidity {A : I → I → ℕ} {π : X → X → L} {a b : X}
    {B : X → X → ℕ} {k : ℕ} (h2 : ∀ z : L, z+z=0)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (diag : ∀ x, B x x = 0)
    (lock : Locked π a b B k) (size : Fintype.card I ≤ k) (f : I → X)
    (hv : Valid A π f) (he : parity A f a b = 1) :
    Fintype.card I = k ∧ Function.Injective f ∧ parity A f = B := by
  let S := univ.image f
  have hs : S.card ≤ Fintype.card I := by
    simpa only [card_univ] using (card_image_le (s := (univ : Finset I)) (f := f))
  obtain ⟨hc, hb⟩ := lock S (parity A f) (hs.trans size) (parity_symm A sym f)
    (fun x y => Nat.mod_lt _ (by decide : 0 < 2)) (parity_zero A f) (project h2 A π f hv) he
  have hh : S.card = Fintype.card I := by omega
  have hi : Function.Injective f := by
    have hin : Set.InjOn f (↑(univ : Finset I)) :=
      card_image_iff.mp (by rw [card_univ]; exact hh)
    exact fun i j h => hin (mem_univ i) (mem_univ j) h
  refine ⟨by omega, hi, ?_⟩
  funext x y
  by_cases h : x = y
  · subst y
    rw [diag]
    by_cases hx : x ∈ univ.image f
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      rw [pull_parity A small f hi, loop]
    · exact parity_zero A f _ _ hx
  · exact hb _ _ h

theorem hit_iff {A : I → I → ℕ} {π : X → X → L} {a b : X}
    {B : X → X → ℕ} {k : ℕ} (h2 : ∀ z : L, z+z=0)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (diag : ∀ x, B x x = 0)
    (lock : Locked π a b B k) (size : Fintype.card I ≤ k)
    (ok : ∀ x, (∑ y, B x y • π x y) = 0) (edge : B a b = 1) (f : I → X) :
    (Valid A π f ∧ parity A f a b = 1) ↔
    Fintype.card I = k ∧ Function.Injective f ∧ parity A f = B := by
  constructor
  · exact fun h => hit_rigidity h2 sym loop small diag lock size f h.1 h.2
  · rintro ⟨_, hi, hp⟩
    exact ⟨recover_valid A f π hi h2 (by rw [hp]; exact ok), by rw [hp,edge]⟩

end SRGAudit
