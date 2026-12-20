import TraceComponents
open Finset Classical Matrix
open scoped InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open Wish Slot Inverse
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] {n : ℕ}
set_option maxHeartbeats 650000

def jetSpan (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] (n : ℕ) :
    Submodule ℝ (Space I C) :=
  Submodule.span ℝ {x | ∃ Y : Mx I, Y.IsHermitian ∧ x = score C Y n}

lemma jet_mem {Y : Mx I} (hy : Y.IsHermitian) :
    score C Y n ∈ jetSpan I C n :=
  Submodule.subset_span ⟨Y,hy,rfl⟩

lemma jet_ext {u v : Space I C} (hu : u ∈ jetSpan I C n) (hv : v ∈ jetSpan I C n)
    (h : ∀ Y : Mx I, Y.IsHermitian → ⟪u,score C Y n⟫_ℝ = ⟪v,score C Y n⟫_ℝ) : u = v := by
  have e : ∀ z ∈ jetSpan I C n, ⟪u-v,z⟫_ℝ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Y,hy,rfl⟩ := hx
      rw [inner_sub_left,h Y hy,sub_self]
    | zero => simp
    | add x y _ _ a b => rw [inner_add_right,a,b,add_zero]
    | smul c x _ a => rw [real_inner_smul_right,a,mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (e _ (Submodule.sub_mem _ hu hv)))

theorem synthesis (C : Type) [Fintype C] (v : Tensor (Fin n) I)
    (hv : v ∈ hermSpan (Fin n) I) :
    ∃ x ∈ jetSpan I C n, (∀ Y : Mx I, Y.IsHermitian →
        ⟪x,score C Y n⟫_ℝ =
          (⟪purePower (Fin n) Y,applyKernel (Slot.gram (Fintype.card C)) v⟫_ℂ).re) ∧
      ‖x‖^2 ≤ (⟪v, applyKernel (Slot.gram (Fintype.card C)) v⟫_ℂ).re := by
  obtain ⟨L,inst,X,w,hx,rfl⟩ := hermSpan_finite hv
  let W := fun l => (w l).re
  refine ⟨∑ l, W l • score C (X l) n,?_,?_,?_⟩
  · exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (jet_mem (hx l)))
  · intro Y hy
    rw [real_eval _ _ hx _ hy,sum_inner]
    exact sum_congr rfl fun l _ => by
      rw [real_inner_smul_left,score_pair C (hx l) hy,if_pos rfl]
  · have q := basis_gram C hx (fun _ : Unit => n) (fun _ => W) () ()
    simp only [kernelMatrix,if_true] at q
    conv_rhs => rw [←inner_conj_symm,Complex.conj_re]
    refine le_trans ?_ (real_energy _ _ hx w)
    rw [packet_pair _ _ _ _ hx,←real_inner_self_eq_norm_sq]
    exact q.le

#print axioms synthesis
end PriorCheck.TraceGram
