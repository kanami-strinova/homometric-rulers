import SlotGram

/-! A cycle is a quotient class under the identifications i ∼ q i.
Fixed points count as cycles. -/
namespace PriorCheck.Slot

variable {S D : Type}

abbrev Cycles (q : Equiv.Perm S) := Quot (fun x y : S => q x = y)

def fixedEquiv (a : ℕ) (q : Equiv.Perm S) :
    {c : S → Fin a // c ∘ q = c} ≃ (Cycles q → Fin a) where
  toFun c := Quot.lift c.val (by
    intro x y h
    change q x = y at h
    subst y
    exact (congrFun c.property x).symm)
  invFun f := ⟨fun i => f (Quot.mk _ i), by
    funext i
    have h : (Quot.mk (fun x y => q x = y) i) = Quot.mk _ (q i) := Quot.sound rfl
    exact congrArg f h.symm⟩
  left_inv _ := rfl
  right_inv f := by
    funext z
    refine Quot.inductionOn z ?_
    intro x
    rfl

variable [Fintype S] [DecidableEq S]

theorem colouring_power (a : ℕ) (q : Equiv.Perm S) :
    colouring a q = (a:ℂ) ^ Nat.card (Cycles q) := by
  classical
  letI : Fintype (Cycles q) := Fintype.ofSurjective (Quot.mk (fun x y : S => q x = y))
    (fun z => Quot.inductionOn z fun x => ⟨x,rfl⟩)
  have hc := Fintype.card_congr (fixedEquiv a q)
  rw [Fintype.card_fun, Fintype.card_fin] at hc
  rw [Nat.card_eq_fintype_card]
  unfold colouring
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_subtype, hc, Nat.cast_pow]

theorem gram_cycles [Fintype D] (a : ℕ) (f : Tensor S D) (x : Index S D) :
    applyKernel (gram a) f x = ((Fintype.card S).factorial : ℂ)⁻¹ *
      ∑ q : Equiv.Perm S, (a:ℂ) ^ Nat.card (Cycles q) * f (rowPerm q x) := by
  rw [gram_apply]
  simp_rw [colouring_power]

#print axioms gram_cycles
end PriorCheck.Slot
