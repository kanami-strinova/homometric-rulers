import Many
open Finset Classical
noncomputable section
namespace SRGAudit
variable {I X L M : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [AddCommGroup L] [Fintype L]

/-- Injection into the *host* X × L, not necessarily into X. -/
def separated (f : I → X) (u : I → L) : Prop :=
  Function.Injective (fun i => (f i, u i))

def test (w : Pairing L) (π : X → X → L) (A : I → I → ℕ)
    (f : I → X) (u : I → L) : ℤ := ∏ i, w.χ (u i) (localRow A π f i)

/-- The signed injective sum via the two coordinate maps into the host.
    Each edge contributes one directed sign and one character from each endpoint. -/
def injMoment (w : Pairing L) (π : X → X → L) (s : X → X → ℤ) (A : I → I → ℕ) :=
  ∑ f : I → X, ∑ u : I → L, if separated f u then
    ∏ i, ∏ j, (s (f i) (f j) * w.χ (u i) (π (f i) (f j))) ^ A i j else 0

def collision (w : Pairing L) (π : X → X → L) (A : I → I → ℕ) (f : I → X) :=
  ∑ u : I → L, if separated f u then (0 : ℤ) else test w π A f u

omit [DecidableEq X] in
theorem collision_identity (w : Pairing L) (π : X → X → L) (A : I → I → ℕ) (s : X → X → ℤ) :
    moment w π s A - injMoment w π s A = ∑ f : I → X, phase A s f * collision w π A f := by
  simp only [moment, injMoment, collision, sum_sub_distrib.symm, fibre_sum, mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun u _ => ?_
  by_cases h : separated f u <;> simp [test, h]

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype L] in
lemma shifted_separation (f : I → X) (u : I → L) (t : X → L) :
    separated f (u + (t ∘ f)) ↔ separated f u := by
  unfold separated Function.Injective
  simp only [Prod.mk.injEq, Pi.add_apply, Function.comp_apply]
  constructor
  · intro h i j e
    exact h ⟨e.1, by rw [e.2, e.1]⟩
  · intro h i j e
    exact h ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2 : u i + t (f i) = u j + t (f i))⟩

omit [DecidableEq I] [Fintype L] in
lemma projected_character (w : Pairing L) (π : X → X → L) (A : I → I → ℕ)
    (f : I → X) (x : X) (z : L) (u : I → L) :
    test w π A f (u + ((fun y => if y = x then z else 0) ∘ f)) =
    test w π A f u * w.χ z (∑ y, parity A f x y • π x y) := by
  simp only [test, Pi.add_apply, Function.comp_apply, w.add_left, prod_mul_distrib,
    parity, parity_smul w.two, push_row, w.chi_sum]
  congr 1
  refine prod_congr rfl ?_
  intro i _
  by_cases hi : f i = x
  · simp only [localRow, hi, if_true, w.chi_sum]
  · simp only [hi, if_false, w.symm 0, w.zero]

omit [DecidableEq X] [Fintype X] in
lemma injected_collision_zero (w : Pairing L) (π : X → X → L) (A : I → I → ℕ)
    (f : I → X) (hf : Function.Injective f) : collision w π A f = 0 := by
  have good : ∀ u : I → L, separated f u := fun _ _ _ h => hf (congrArg Prod.fst h)
  simp [collision, good]

lemma collision_cancel (w : Pairing L) (π : X → X → L) (A : I → I → ℕ)
    (f : I → X) (x : X) (bad : (∑ y, parity A f x y • π x y) ≠ 0) :
    collision w π A f = 0 := by
  obtain ⟨z, hz⟩ := w.detects _ bad
  let t : X → L := fun y => if y = x then z else 0
  let F := fun u : I → L => if separated f u then 0 else test w π A f u
  have h (u : I → L) : F (u + t ∘ f) = -(F u) := by
    unfold F
    rw [shifted_separation, projected_character, hz]
    split <;> simp
  have hs := Equiv.sum_comp (Equiv.addRight (t ∘ f)) F
  change (∑ u, F (u + t ∘ f)) = ∑ u, F u at hs
  simp only [h, sum_neg_distrib] at hs
  change ∑ u, F u = 0
  omega

variable {π : X → X → L} {a b : X} {A : I → I → ℕ}
    {B : X → X → ℕ} {k : ℕ}

theorem collide_hit (w : Pairing L)
    (sym : ∀ i j, A i j = A j i)
    (lock : Locked π a b B k) (size : Fintype.card I ≤ k) (f : I → X)
    (hit : parity A f a b = 1) : collision w π A f = 0 := by
  by_cases ok : ∀ x, (∑ y, parity A f x y • π x y) = 0
  · have c : (univ.image f).card ≤ Fintype.card I := by
      simpa only [card_univ] using (card_image_le (s := (univ : Finset I)) (f := f))
    have hh := (lock _ _ (c.trans size) (parity_symm A sym f)
      (fun x y => Nat.mod_lt _ (by decide : 0 < 2)) (parity_zero A f) ok hit).1
    have inj : Set.InjOn f (↑(univ : Finset I)) :=
      card_image_iff.mp (by rw [card_univ]; omega)
    exact injected_collision_zero w π A f (fun i j h => inj (mem_univ i) (mem_univ j) h)
  · obtain ⟨x, hx⟩ := not_forall.mp ok
    exact collision_cancel w π A f x hx

theorem collision_flip (w : Pairing L) (s : X → X → ℤ)
    (sym : ∀ i j, A i j = A j i)
    (lock : Locked π a b B k) (size : Fintype.card I ≤ k) :
    moment w π (flip s a b) A - injMoment w π (flip s a b) A =
    moment w π s A - injMoment w π s A := by
  rw [collision_identity, collision_identity]
  refine sum_congr rfl ?_
  intro f _
  rw [flip_phase, sign_of_parity]
  by_cases h : parity A f a b = 1
  · simp [collide_hit w sym lock size f h]
  · unfold parity at h
    simp [h]

variable {aa bb : M → X} {T : M → X → X → ℕ}

theorem collision_lists (w : Pairing L)
    (sym : ∀ i j, A i j = A j i)
    (F : Family π aa bb T k) (size : Fintype.card I ≤ k) (ms : List M) :
    moment w π (signs aa bb ms) A - injMoment w π (signs aa bb ms) A =
    moment w π (fun _ _ => 1) A - injMoment w π (fun _ _ => 1) A := by
  induction ms with
  | nil => rfl
  | cons i ms ih =>
    rw [signs, collision_flip w _ sym (F.lock i) size, ih]

/-- At and below the threshold, switch differences of actual host-injective
    sums coincide with switch differences of unrestricted sums. -/
theorem signed_many_injective [DecidableEq L] (w : Pairing L)
    (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) (F : Family π aa bb T k)
    (size : Fintype.card I ≤ k) (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup) :
    injMoment w π (signs aa bb neg) A - injMoment w π (signs aa bb pos) A =
      if Fintype.card I = k then
        2 * (Fintype.card L : ℤ)^k * ((pos.map fun i => (copies A (T i) : ℤ)).sum
          - (neg.map fun i => (copies A (T i) : ℤ)).sum)
      else 0 := by
  rw [← signed_many w sym loop small F size neg pos hn hp]
  linarith [collision_lists w sym F size neg, collision_lists w sym F size pos]
end SRGAudit

