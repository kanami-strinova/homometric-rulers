import GramFinite
open scoped Topology InnerProductSpace ComplexConjugate
open Matrix Finset
noncomputable section
namespace PriorCheck.Slot
open Wish
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]


def CoordReal (f : Tensor S D) : Prop := ∀ x : Index S D, conj (f x.swap) = f x

omit [DecidableEq D] [Fintype D] in
lemma real_power {W : Mx D} (hw : W.IsHermitian) (x : Index S D) :
    conj (purePower S W x.swap) = purePower S W x := by
  change conj (∏ i, W (x.2 i) (x.1 i)) = ∏ i, W (x.1 i) (x.2 i)
  rw [map_prod]
  exact prod_congr rfl (fun i _ => hw.apply _ _)

omit [DecidableEq D] in
lemma extract_sum {L : Type} [Fintype L] (X : L → Mx D) (w : L → ℂ) (x : Index S D) :
    (∑ l, w l • purePower S (X l)) x = ∑ l, w l * purePower S (X l) x := by
  let T : Tensor S D →ₗ[ℂ] ℂ :=
    { toFun := fun z => z x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change T (∑ l, w l • purePower S (X l)) = _
  simp only [map_sum,map_smul]
  rfl

omit [DecidableEq D] in
lemma sum_real_part {L : Type} [Fintype L] {X : L → Mx D} (hx : ∀ l, (X l).IsHermitian)
    (w : L → ℂ) (x : Index S D) :
    (∑ l, ((w l).re : ℂ) • purePower S (X l)) x =
      ((∑ l, w l • purePower S (X l)) x + conj ((∑ l, w l • purePower S (X l)) x.swap)) / 2 := by
  rw [extract_sum,extract_sum,extract_sum,map_sum,← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul,real_power (hx l)]
  have hu : ((w l).re : ℂ) = (w l + conj (w l)) / 2 := by
    exact Complex.re_eq_add_conj _
  rw [hu]; ring

omit [DecidableEq D] in
theorem hermSpan_real {f : Tensor S D} (hf : f ∈ hermSpan S D) (hr : CoordReal f) :
    ∃ (L : Type) (_ : Fintype L) (X : L → Mx D) (w : L → ℝ),
      (∀ l, (X l).IsHermitian) ∧ f = ∑ l, (w l : ℂ) • purePower S (X l) := by
  obtain ⟨L,i,X,w,hx,he⟩ := hermSpan_finite hf
  refine ⟨L,i,X,fun l => (w l).re,hx,?_⟩
  ext x : 1
  rw [sum_real_part hx w x,← he,hr]
  ring

#print axioms hermSpan_real
end PriorCheck.Slot