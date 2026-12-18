import Walsh
open Finset
noncomputable section
namespace SRGAudit.Walsh
variable {E T : Type} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]

/-- The integer orbit matrix. Each labelled edge set appears just once. -/
def entry (tp : (E → Bool) → T) (b : T) (f : E → Bool) :=
   ∑ z, if tp z = b then char z f else 0

def coord (tp : (E → Bool) → T) (rep : T → (E → Bool)) (v : T → ℤ) (b : T) :=
   ∑ j, v j * entry tp b (rep j)

/-- All we require from a labelling convention is a section and invariance
    of the sum along each class. No division by an orbit size is needed. -/
theorem square (tp : (E → Bool) → T) (rep : T → (E → Bool))
    (sec : ∀ i, tp (rep i) = i)
    (inv : ∀ j f, entry tp j (rep (tp f)) = entry tp j f)
    (b i : T) :
    (∑ j, entry tp j (rep i) * entry tp b (rep j)) =
       if i = b then (2:ℤ)^Fintype.card E else 0 := by
  have comm (x y : E → Bool) : char x y = char y x := by
    apply prod_congr rfl
    intro e _
    cases x e <;> cases y e <;> rfl
  calc
    _ = ∑ f, char f (rep i) * entry tp b f := by
      unfold entry at *
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp only [Fintype.sum_ite_eq,inv]
    _ = ∑ z, if tp z = b then ∑ f, char f (rep i) * char f z else 0 := by
      simp only [entry, mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro z _
      by_cases hz : tp z = b
      · simp [hz,fun f => comm z f]
      · simp [hz]
    _ = _ := by
      simp only [ortho]
      rw [sum_eq_single (rep i)]
      · simp [sec]
      · intro x _ hx; simp [Ne.symm hx]
      · simp

theorem double (tp : (E → Bool) → T) (rep : T → (E → Bool))
    (sec : ∀ i, tp (rep i) = i)
    (inv : ∀ j f, entry tp j (rep (tp f)) = entry tp j f)
    (v : T → ℤ) (b : T) :
    coord tp rep (coord tp rep v) b = v b * 2^Fintype.card E := by
  simp only [coord, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, square tp rep sec inv]
  rw [sum_eq_single b]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem realized (tp : (E → Bool) → T) (rep : T → (E → Bool))
    (sec : ∀ i, tp (rep i) = i)
    (inv : ∀ j f, entry tp j (rep (tp f)) = entry tp j f)
    (q k : ℕ) (change v : T → ℤ)
    (h : ∀ b, coord tp rep change b = 2 * (q:ℤ)^k * coord tp rep v b) :
    ∀ i, change i = 2 * (q:ℤ)^k * v i := by
  intro i
  apply mul_right_cancel₀ (by positivity : (2:ℤ)^Fintype.card E ≠ 0)
  rw [mul_assoc, ← double tp rep sec inv v i, ← double tp rep sec inv change i]
  have he : coord tp rep change = fun b => 2 * (q:ℤ)^k * coord tp rep v b := funext h
  rw [he]
  change (∑ b, 2 * (q:ℤ)^k * coord tp rep v b * entry tp i (rep b)) =
     2 * (q:ℤ)^k * ∑ b, coord tp rep v b * entry tp i (rep b)
  rw [mul_sum]
  exact sum_congr rfl fun b _ => mul_assoc _ _ _

end SRGAudit.Walsh
