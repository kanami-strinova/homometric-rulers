import ShapeSeries
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

/-- Real second-moment space. X may be infinite dimensional. No
    completeness or choice of an orthonormal basis is required. -/
structure Moment (X : Type) [AddCommGroup X] where
  pair : X → X → ℝ
  scale : ℝ → X → X
  pos : ∀ x, 0 ≤ pair x x
  sym : ∀ x y, pair x y = pair y x
  add : ∀ x y z, pair (x+y) z = pair x z + pair y z
  mul : ∀ a x y, pair (scale a x) y = a * pair x y

namespace Moment
variable {X I : Type} [AddCommGroup X] [Fintype I]
variable (M : Moment X)

lemma zero (x : X) : M.pair 0 x = 0 := by
  have h := M.add 0 0 x
  rw [zero_add] at h;linarith

lemma expand (x y : X) :
    M.pair (x + M.scale (-1) y) (x + M.scale (-1) y) =
      M.pair x x - 2*M.pair x y + M.pair y y := by
  rw [M.add,M.mul,M.sym x (x+_),M.sym y (x+_),M.add,M.add,M.mul,M.mul,M.sym y x]
  ring

lemma sum_pair (f : I → X) (y : X) : M.pair (∑ i, f i) y = ∑ i, M.pair (f i) y := by
  suffices ∀ S : Finset I, M.pair (∑ i ∈ S, f i) y = ∑ i ∈ S, M.pair (f i) y from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [M.zero]
  | @insert i S out ih => rw [sum_insert out,sum_insert out,M.add,ih]

def rule (p : I → X) (g c : I → ℝ) := ∑ i, M.scale (c i / g i) (p i)
def diagonal (p : I → X) (g : I → ℝ) :=
  (∀ i, 0 < g i) ∧ ∀ i j, M.pair (p i) (p j) = if i=j then g i else 0

variable {M} {p : I → X} {g : I → ℝ}
theorem exact_coefficients (h : M.diagonal p g) (c : I → ℝ) (i : I) :
    M.pair (M.rule p g c) (p i) = c i := by
  simp only [rule,M.sum_pair,M.mul,h.2,mul_ite,mul_zero,Fintype.sum_ite_eq']
  exact div_mul_cancel₀ _ (h.1 i).ne'

theorem pair_rule (M : Moment X) (p : I → X) (g c : I → ℝ) (x : X) :
    M.pair (M.rule p g c) x = ∑ i, c i / g i * M.pair x (p i) := by
  rw [rule,M.sum_pair]
  exact sum_congr rfl fun _ _ => by rw [M.mul,M.sym]

theorem rule_variance (h : M.diagonal p g) (c : I → ℝ) :
    M.pair (M.rule p g c) (M.rule p g c) = ∑ i, (c i)^2 / g i := by
  rw [pair_rule]
  exact sum_congr rfl fun i _ => by rw [exact_coefficients h];ring

theorem bessel (h : M.diagonal p g) (x : X) :
    (∑ i, (M.pair x (p i))^2 / g i) ≤ M.pair x x := by
  let c := fun i => M.pair x (p i)
  let y := M.rule p g c
  have e : M.pair y y = ∑ i, (M.pair x (p i))^2 / g i := rule_variance h c
  have eq : M.pair x y = M.pair y y := by
    rw [M.sym x y]
    unfold y
    rw [M.pair_rule,M.pair_rule]
    exact sum_congr rfl fun i _ => by rw [exact_coefficients h]
  have z := M.pos (x + M.scale (-1) y)
  rw [M.expand,eq,e] at z
  linarith

theorem centered (c : I → ℝ) (one : X) (h : ∀ i, M.pair one (p i) = 0) :
    M.pair one (M.rule p g c) = 0 := by
  rw [M.sym,M.pair_rule]
  simp [h]

end Moment
#print axioms Moment.exact_coefficients
#print axioms Moment.rule_variance
#print axioms Moment.bessel
#print axioms Moment.centered
end PriorCheck.Shape
