import SlotCycles

/-! Colouring recurrence upon inserting a letter into a nontrivial cycle. -/
namespace PriorCheck.Slot
variable {S : Type} [DecidableEq S]

theorem fixed_swap {A : Type} (c : S → A) {q : Equiv.Perm S} {i j : S} (hi : q i = i) :
    c ∘ (Equiv.swap i j * q : Equiv.Perm S) = c ↔ (c ∘ q = c ∧ c i = c j) := by
  have aux (h : c i = c j) : c ∘ (Equiv.swap i j * q : Equiv.Perm S) = c ∘ q := by
    funext x
    change c (Equiv.swap i j (q x)) = c (q x)
    by_cases hx : q x = i
    · simp [hx,h]
    by_cases hy : q x = j
    · simp [hy,h]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  constructor
  · intro h
    have he : c i = c j := by simpa [hi] using (congrFun h i).symm
    exact ⟨(aux he).symm.trans h, he⟩
  · exact fun h => (aux h.2).trans h.1

theorem fixed_update {A : Type} {c : S → A} {q : Equiv.Perm S} {i : S} (hi : q i = i)
    (hc : c ∘ q = c) (v : A) : (Function.update c i v) ∘ q = Function.update c i v := by
  funext x
  by_cases hx : x = i
  · subst x
    exact congrArg (Function.update c i v) hi
  have hn : q x ≠ i := fun e => hx (q.injective (e.trans hi.symm))
  simp [Function.update_of_ne hx,Function.update_of_ne hn, show c (q x) = c x from congrFun hc x]

def insertEquiv (a : ℕ) {q : Equiv.Perm S} {i j : S} (hi : q i = i) (hne : i ≠ j) :
    {c : S → Fin a // c ∘ q = c} ≃
      Fin a × {c : S → Fin a // c ∘ (Equiv.swap i j * q : Equiv.Perm S) = c} where
  toFun c := (c.val i, ⟨Function.update c.val i (c.val j), (fixed_swap _ hi).mpr
    ⟨fixed_update hi c.property _, by simp [hne.symm]⟩⟩)
  invFun z := ⟨Function.update z.2.val i z.1, fixed_update hi ((fixed_swap _ hi).mp z.2.property).1 _⟩
  left_inv c := by apply Subtype.ext; simp
  right_inv z := by
    have he := ((fixed_swap _ hi).mp z.2.property).2
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp
    · simp [hne.symm,← he]

variable [Fintype S]
theorem colouring_card (a : ℕ) (q : Equiv.Perm S) :
    colouring a q = (Fintype.card {c : S → Fin a // c ∘ q = c} : ℂ) := by
  unfold colouring
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype]

theorem colouring_insert (a : ℕ) {q : Equiv.Perm S} {i j : S} (hi : q i = i) (hne : i ≠ j) :
    colouring a q = (a : ℂ) * colouring a (Equiv.swap i j * q) := by
  rw [colouring_card, colouring_card, Fintype.card_congr (insertEquiv a hi hne),
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

#print axioms colouring_insert
end PriorCheck.Slot
