import NormalMeasure
open MeasureTheory Finset
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law
variable {I A : Type} [Fintype I] [Fintype A]

omit [Fintype I] in
lemma hull_convex (v : A → Space I) : Convex ℝ {x | Hull v x} := by
  intro x hx y hy a b ha hb e
  change Hull v _
  have h := convex (v:=v) (x:=x) (y:=y) hx hy hb (by linarith)
  rw [show a = 1-b by linarith]
  exact h

omit [Fintype I] in
lemma hull_compact (v : A → Space I) : IsCompact {x | Hull v x} := by
  let S := Set.Icc (0 : A → ℝ) 1 ∩ {p : A → ℝ | ∑ a,p a = 1}
  have cs : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ fun i _ =>
      continuous_apply i) continuous_const)
  let F : (A → ℝ) → Space I := fun p i => ∑ a, p a * v a i
  have cf : Continuous F := continuous_pi fun _ => continuous_finset_sum _ fun i _ =>
    (continuous_apply i).mul continuous_const
  have e : {x | Hull v x} = F '' S := by
    ext x
    constructor
    · rintro ⟨p,hp,ep,h⟩
      refine ⟨p,⟨⟨hp,?_⟩,ep⟩,funext fun i => (h i).symm⟩
      intro a
      exact (single_le_sum (f:=p) (fun j _ => hp j) (mem_univ a)).trans_eq ep
    · rintro ⟨p,⟨⟨hp,_⟩,ep⟩,rfl⟩
      exact ⟨p,hp,ep,fun _ => rfl⟩
  rw [e]
  exact cs.image cf

lemma coordinates (k r : ℕ) :
    Fintype.card (Coord k r) = 2^(k+r) * (2^(k+r)-1) := by
  rw [Fintype.card_prod,Fintype.card_coe]
  unfold rows
  rw [card_erase_of_mem (mem_univ _),card_univ,sizeVec,mul_comm]

variable {k r n : ℕ} {t s : ℝ}

lemma nontrivial (h : Hard k r n t) :
    ∃ x, Hull (vertices (k:=k) (r:=r) t) x ∧ ∃ i, x i ≠ 0 := by
  obtain ⟨a,ha⟩ := h.2.2.2 (fun _ => 0)
  refine ⟨_,vertex _ a,?_⟩
  by_contra! hz
  have he : err (vertices t a) 0 = 0 := by simp [err,hz]
  simp only [he,sum_const_zero,zero_div] at ha
  exact (not_lt_of_ge ha) (by positivity)

#print axioms hull_compact
#print axioms coordinates
#print axioms nontrivial
end LinearCode.Gauss.Normal