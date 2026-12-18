import FiniteLower
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
open Finset
namespace LinearCode
structure Bit where
  val : Bool
  deriving DecidableEq
instance : Fintype Bit := Fintype.ofEquiv Bool ⟨Bit.mk, Bit.val,fun _ => rfl,fun _ => rfl⟩
instance : Zero Bit := ⟨⟨false⟩⟩
instance : Add Bit := ⟨fun x y => ⟨xor x.val y.val⟩⟩
instance : Neg Bit := ⟨id⟩
instance : AddCommGroup Bit where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide

abbrev X (k : ℕ) := Fin k → Bit
abbrev Vec (k r : ℕ) := X k × X r
variable {k r : ℕ}
lemma sizeX (k : ℕ) : Fintype.card (X k) = 2 ^ k := by
  have h : Fintype.card Bit = 2 := by decide
  simp only [X,Fintype.card_fun,Fintype.card_fin,h]
lemma sizeVec (k r : ℕ) : Fintype.card (Vec k r) = 2^(k+r) := by
  simp only [Vec,Fintype.card_prod,sizeX,pow_add]
lemma doubleX (x : X k) : x+x = 0 := by
  funext i
  exact (show ∀ u : Bit, u+u=0 by decide) _
lemma doubleV (x : Vec k r) : x+x = 0 := by
  exact Prod.ext (doubleX x.1) (doubleX x.2)

variable {W : Type} [AddCommGroup W]
def ev (C : Fin k → W) (x : X k) : W := ∑ i, if x i = 0 then 0 else C i

lemma ev_add (C D : Fin k → W) (x : X k) : ev (C+D) x = ev C x + ev D x := by
  unfold ev
  rw [←sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; split <;> simp

lemma add_ev (dbl : ∀ w : W, w+w=0) (C : Fin k → W) (x y : X k) :
    ev C (x+y) = ev C x + ev C y := by
  unfold ev
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have bit (a b : Bit) : a+b=0 ↔ a=b := (show ∀ u v : Bit, u+v=0 ↔ u=v by decide) _ _
  have only (a b : Bit) : a ≠ 0 → b ≠ 0 → a=b :=
    (show ∀ u v : Bit, u ≠ 0 → v ≠ 0 → u=v by decide) _ _
  simp only [Pi.add_apply,bit]
  have aux := only (x i) (y i)
  split_ifs <;> simp_all

@[simp] lemma ev_zero (C : Fin k → W) : ev C 0 = 0 := by simp [ev]
def unitBit (i : Fin k) : X k := fun j => if j=i then ⟨true⟩ else 0
@[simp] lemma col (C : Fin k → W) (i : Fin k) : ev C (unitBit i) = C i := by
  have h : (⟨true⟩ : Bit) ≠ 0 := by decide
  rw [ev,sum_eq_single i]
  · simp [unitBit,h]
  · intro j _ ne; simp [unitBit,ne]
  · simp


lemma ev_change (x : X k) (hx : x ≠ 0) : ∃ f : W → Fin k → W, ∀ v, ev (f v) x = v := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine ⟨fun v j => if j=i then v else 0,fun v => ?_⟩
  rw [ev,sum_eq_single i]
  · simp [hi]
  · intro j _ ne; simp [ne]
  · simp
#print axioms ev_change
#print axioms add_ev
end LinearCode
