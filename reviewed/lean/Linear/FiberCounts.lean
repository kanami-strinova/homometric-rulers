import Moments
open Finset
noncomputable section
namespace LinearCode.Law

def matrixLaw (k r : ℕ) (b : Noise k r) := act b.val

lemma fiber_card (k r : ℕ) (b : Noise k r) (y : Vec k r) :
    (if (0 : Vec k r) = y then (1:ℝ) else 0) + S (matrixLaw k r) b y =
      ((univ.filter (fun x => act b.val x = y)).card : ℝ) := by
  have z : act b.val 0 = 0 := by simp [act]
  have e := add_sum_erase univ (fun u => H (matrixLaw k r) b u y)
    (mem_univ (0:Vec k r))
  change H (matrixLaw k r) b 0 y + S (matrixLaw k r) b y = _ at e
  rw [show H (matrixLaw k r) b 0 y = _ from
    (show H (matrixLaw k r) b 0 y = if (0:Vec k r) = y then (1:ℝ) else 0
      by simp only [H,matrixLaw,z])] at e
  rw [e]
  simp only [H,matrixLaw,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem zero_count (k r : ℕ) (b : Noise k r) :
    S (matrixLaw k r) b 0 = (2:ℝ)^r - 1 := by
  have e := fiber_card k r b 0
  rw [if_pos rfl,b.property,Nat.cast_pow,Nat.cast_ofNat] at e
  linarith

/-- Translation by a single preimage gives a bijection onto the kernel. -/
lemma translate_fiber (k r : ℕ) (b : Noise k r) (x : Vec k r) :
    (univ.filter (fun u => act b.val u = act b.val x)).card = 2^r := by
  refine Eq.trans ?_ b.property
  apply card_bij (fun u _ => u + x)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,by rw [additive,(mem_filter.mp hu).2,doubleV]⟩
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro u hu
    refine ⟨u+x,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [additive,(mem_filter.mp hu).2,zero_add]
    · rw [add_assoc,doubleV,add_zero]

theorem nonzero_count (k r : ℕ) (b : Noise k r) (y : Vec k r) (hy : y ≠ 0) :
    S (matrixLaw k r) b y = 0 ∨ S (matrixLaw k r) b y = (2:ℝ)^r := by
  have e := fiber_card k r b y
  rw [if_neg hy.symm,zero_add] at e
  by_cases nonempty : ∃ x, act b.val x = y
  · obtain ⟨x,rfl⟩ := nonempty
    right
    rw [e,translate_fiber,Nat.cast_pow,Nat.cast_ofNat]
  · left
    have h : (univ.filter fun x => act b.val x = y) = ∅ := by
      ext x
      simp [show act b.val x ≠ y from fun hx => nonempty ⟨x,hx⟩]
    rw [e,h,card_empty,Nat.cast_zero]

end LinearCode.Law
#print axioms LinearCode.Law.zero_count
#print axioms LinearCode.Law.nonzero_count
