import TraceEdge
open Finset Equiv Classical Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PriorCheck.TraceGram
open Slot Wish
variable {D : Type} [Fintype D]
set_option maxHeartbeats 1000000

lemma column_sum (X Y : Mx D) (n : ℕ) (σ : Perm (Fin n)) (x : Fin n → D) :
    ∑ y : Fin n → D, purePower (Fin n) X (rowPerm σ (x,y)) *
       star (purePower (Fin n) Y (x,y)) = closed (X * Yᴴ) σ x := by
  change (∑ y : Fin n → D, (∏ i, X (x (σ i)) (y i)) *
    star (∏ i, Y (x i) (y i))) = _
  simp only [star_prod,← prod_mul_distrib,closed,mul_apply,conjTranspose_apply]
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => D)
    (fun (i : Fin n) j => X (x (σ i)) j * star (Y (x i) j))).symm

theorem pairing (a : ℕ) (X Y : Mx D) (n : ℕ) :
    ⟪purePower (Fin n) Y, applyKernel (gram a) (purePower (Fin n) X)⟫_ℂ =
      ((n.factorial:ℂ)⁻¹ * total a (X * Yᴴ) n) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ x : Index (Fin n) D, applyKernel (gram a) (purePower (Fin n) X) x *
    star (purePower (Fin n) Y x)) = _
  simp only [gram_apply,Fintype.card_fin,mul_assoc,sum_mul,←mul_sum]
  congr 1
  rw [sum_comm]
  unfold total
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,←mul_sum,column_sum]

#print axioms pairing
end PriorCheck.TraceGram