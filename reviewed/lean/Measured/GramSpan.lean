import GramOrbit
open scoped Topology InnerProductSpace ComplexConjugate
open Matrix Finset
noncomputable section
namespace PriorCheck.Slot
open Wish
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem symmetric_of_hermSpan {f : Tensor S D} (hf : f ∈ hermSpan S D) :
    ∀ p, move p f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W,_,rfl⟩ := hx
    exact power_symmetric W
  | zero => intro p; ext x : 1; rfl
  | add x y _ _ hx hy =>
    intro p
    rw [show move p (x+y) = move p x + move p y from rfl,hx,hy]
  | smul c x _ hx =>
    intro p
    rw [show move p (c • x) = c • move p x from rfl,hx]

theorem hermSpan_of_symmetric {f : Tensor S D} (hf : ∀ p, move p f = f) :
    f ∈ hermSpan S D := by
  let K := hermSpan S D
  let q := K.orthogonalProjection f
  have he : f - (q : Tensor S D) = 0 := by
    apply symmetric_zero _ (Submodule.sub_orthogonalProjection_mem_orthogonal f)
    intro p
    rw [show move p (f - (q : Tensor S D)) = move p f - move p (q : Tensor S D) from rfl,
        hf,symmetric_of_hermSpan q.property]
  rw [sub_eq_zero.mp he]
  exact q.property

theorem hermSpan_iff {f : Tensor S D} :
    f ∈ hermSpan S D ↔ ∀ p, move p f = f :=
  ⟨symmetric_of_hermSpan,hermSpan_of_symmetric⟩

theorem project_hermSpan (alt : Bool) (m : ℕ) {f : Tensor S D} (hf : f ∈ hermSpan S D) :
    project alt m univ f ∈ hermSpan S D :=
  hermSpan_of_symmetric (symmetric_project alt m f (symmetric_of_hermSpan hf))

omit [Fintype D] [Fintype S] [DecidableEq S] [DecidableEq D] in
lemma both_conj (p q : Equiv.Perm S) (x : Index S D) :
    rowPerm (conjugate p q) (bothPerm p x) = bothPerm p (rowPerm q x) := by
  have h := congrArg Prod.fst (row_conj p q x)
  exact Prod.ext h rfl

omit [DecidableEq D] [Fintype D] in
lemma gram_move (a : ℕ) (p : Equiv.Perm S) (x y : Index S D) :
    gram a (bothPerm p x) (bothPerm p y) = gram a x y := by
  classical
  unfold gram
  congr 1
  symm
  refine Fintype.sum_equiv (conjugate p) _ _ ?_
  intro q
  simp only [both_conj,Equiv.apply_eq_iff_eq,colouring_conj]

omit [DecidableEq D] in
lemma move_gram (a : ℕ) (p : Equiv.Perm S) (f : Tensor S D) :
    move p (applyKernel (gram a) f) = applyKernel (gram a) (move p f) := by
  ext x : 1
  change (∑ y, gram a (bothPerm p x) y * f y) = ∑ y, gram a x y * f (bothPerm p y)
  symm
  exact Fintype.sum_equiv (bothPerm p) _ _ (fun y => by rw [gram_move])

theorem gram_hermSpan (a : ℕ) {f : Tensor S D} (hf : f ∈ hermSpan S D) :
    applyKernel (gram a) f ∈ hermSpan S D := by
  apply hermSpan_of_symmetric
  intro p
  rw [move_gram,symmetric_of_hermSpan hf]

#print axioms hermSpan_iff
#print axioms gram_hermSpan
#print axioms project_hermSpan
end PriorCheck.Slot