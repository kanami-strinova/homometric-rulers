import BasisProjection
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
variable {D E K : Type} [Fintype D] [Fintype E] [Fintype K]
    {b : ℕ} {mu : Fin b → ℕ}

def tensorSwap (U D : Type) : Action U (U → D) :=
  fun i j => (Equiv.swap i j).arrowCongr (Equiv.refl D)

/-- The column expansion of the projected tensor follows from the column
    expansions of its basis vectors, regardless of the input matrix. -/
def column_tensor (V : K → RowWords mu D → ℝ) (X : D → E → ℝ)
    (p : ∀ k, ColSum (tensorSwap (Cell mu) D) mu (V k)) :
    ColSum (rowSwap (Cell mu) D E) mu (imagePower V X) := by
  let T := Σ k, Fin (p k).d
  let e := (Fintype.equivFin T).symm
  let W := fun k => analysisRow (power X) (V k)
  let val := fun (j : T) (x : RowWords mu D × RowWords mu E) =>
    (p j.1).values j.2 x.1 * W j.1 x.2
  refine ⟨_,fun r => (p (e r).1).loc (e r).2,fun r => val (e r),?_,?_⟩
  · intro x
    rw [Fintype.sum_equiv e _ (fun j => val j x) (fun _ => rfl),Fintype.sum_sigma]
    apply sum_congr rfl
    intro k _
    change V k x.1 * W k x.2 = ∑ r, (p k).values r x.1 * W k x.2
    rw [←sum_mul,(p k).expand]
  · intro r i j ne eq x
    change (p (e r).1).values (e r).2 (tensorSwap (Cell mu) D i j x.1) * W (e r).1 x.2 = _
    rw [(p (e r).1).antisym (e r).2 i j ne eq,neg_mul]

#print axioms column_tensor
end PriorCheck.Branch