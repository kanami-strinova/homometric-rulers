import TensorGram
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape
set_option maxHeartbeats 150000
variable {D E K : Type} [Fintype K] [Fintype D] [LinearOrder D] [Fintype E]
    {b : ℕ} {mu : Fin b → ℕ}

abbrev RowWords (mu : Fin b → ℕ) (D : Type) := Cell mu → D

abbrev Records (mu : Fin b → ℕ) (D : Type) :=
  (Fin (Fintype.card (Cell mu)) → Cell mu) × RowWords mu D

def diagrams (mu : Fin b → ℕ) (D : Type) [Fintype D] [LinearOrder D] :
    Finset (Records mu D) :=
  (tableaux (fun i => (row mu i).val) (col mu) (Fintype.card (Cell mu))) ×ˢ
    (univ.filter (semi (D:=D) (row mu) (col mu)))

theorem total_weight (mu : Fin b → ℕ) (x : D → ℝ) :
    (∑ q ∈ diagrams mu D, wk x q.2) =
      dimension (row mu) (col mu) * schur (row mu) (col mu) x := by
  rw [diagrams,sum_product]
  simp only [sum_const,nsmul_eq_mul]
  unfold dimension schur wk
  congr 4
  apply Subsingleton.elim

/-- An orthonormal family with semistandard weights. It may be smaller
    than the set of all standard/semistandard pairs. The labels are
    combinatorial; they are not numerical bounds on the projection. -/
structure BasisData (mu : Fin b → ℕ) (D K : Type)
    [Fintype D] [LinearOrder D] [Fintype K] where
  V : K → RowWords mu D → ℝ
  orth : ortho V
  record : K → Records mu D
  label : ∀ k, record k ∈ diagrams mu D
  single : Function.Injective record
  pure : ∀ k u, V k u ≠ 0 → pureWeight u (record k).2

theorem projected {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x) (p : BasisData mu D K) :
    energy (imagePower p.V X) ≤ dimension (row mu) (col mu) * schur (row mu) (col mu) x := by
  rw [projection_trace hx p.orth (fun k => (p.record k).2) p.pure,←total_weight]
  calc
    _ = ∑ q ∈ univ.image p.record, wk x q.2 := (sum_image p.single.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q h
        obtain ⟨k,_,rfl⟩ := mem_image.mp h
        exact p.label k
      · exact fun _ _ _ => prod_nonneg (fun _ _ => diag hx _)

theorem full_projection {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x) (p : BasisData mu D K)
    (all : ∀ q ∈ diagrams mu D, ∃ k, p.record k = q) :
    energy (imagePower p.V X) = dimension (row mu) (col mu) * schur (row mu) (col mu) x := by
  have full : diagrams mu D = univ.image p.record := by
    ext q
    simp only [mem_image,mem_univ,true_and]
    exact ⟨all q,by rintro ⟨k,rfl⟩; exact p.label k⟩
  rw [projection_trace hx p.orth (fun k => (p.record k).2) p.pure,←total_weight,full,
    sum_image p.single.injOn]

/-- Slot swap on the row index of a tensor, leaving the column index fixed. -/
def rowSwap (U D E : Type) : Action U ((U → D) × (U → E)) := fun i j =>
  Equiv.prodCongr ((Equiv.swap i j).arrowCongr (Equiv.refl D)) (Equiv.refl (U → E))

omit [Fintype D] [LinearOrder D] [Fintype E] in
lemma rowSwap_apply {U : Type} (a b c : U) (x : (U → D) × (U → E)) :
    (rowSwap U D E a b x).1 c = x.1 (Equiv.swap a b c) ∧
      (rowSwap U D E a b x).2 = x.2 := ⟨rfl,rfl⟩

#print axioms full_projection
#print axioms projected
end PriorCheck.Branch