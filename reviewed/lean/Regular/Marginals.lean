import AllDirections
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

def term (A : Pattern n) (W : V → V → ℤ) (f : Fin n → V) :=
  ∏ i, ∏ j, if upper i j then W (f i) (f j) ^ A i j else 1

def sameExcept (i : Fin n) (W W' : V → V → ℤ) (f g : Fin n → V) :=
  ∀ u v, u ≠ i → v ≠ i → (f u = f v ↔ g u = g v) ∧ W (f u) (f v) = W' (g u) (g v)

def Marginal (n : ℕ) (W W' : V → V → ℤ) :=
  ∀ i : Fin n, ∀ X Y : (Fin n → V) → ℤ,
    (∀ f g, sameExcept i W W' f g → X f = Y g) → (∑ f, X f) = ∑ g, Y g

def Moments (W W' : V → V → ℤ) :=
  (∀ x y, (∑ u, W u x) = ∑ u, W' u y) ∧
  (∀ x y z w, (x=y ↔ z=w) → W x y = W' z w →
    (∑ u, W u x * W u y) = ∑ u, W' u z * W' u w)

end SRGAudit.Plant.Nec
