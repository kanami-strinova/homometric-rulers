import CommonScatter
open Finset Filter MeasureTheory Matrix
open scoped Topology ComplexOrder ComplexConjugate ENNReal Real
noncomputable section
namespace PriorCheck.Scatter
open LinearCode.Gauss Wish
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1400000

lemma cone_open (I : Type) [Fintype I] [DecidableEq I] : IsOpen (cone I) := by
  apply isOpen_iff_mem_nhds.mpr
  intro θ h
  let B := {p : Param I × (I → ℂ) | dot p.1 (cell p.2) < mass p.2}
  have op : IsOpen B := by
    apply isOpen_lt
    · unfold dot
      apply continuous_finset_sum
      intro i _
      apply Continuous.mul (by fun_prop)
      unfold cell
      simp only
      have v : Continuous (fun p : Param I × (I → ℂ) => conj (p.2 i.1) * p.2 i.2.1) :=
        (Complex.continuous_conj.comp ((continuous_apply i.1).comp continuous_snd)).mul
          ((continuous_apply i.2.1).comp continuous_snd)
      split
      · exact Complex.continuous_im.comp v
      · exact Complex.continuous_re.comp v
    · unfold mass
      fun_prop
  have incl : ({θ} : Set (Param I)) ×ˢ Metric.sphere (0 : I → ℂ) 1 ⊆ B := by
    rintro ⟨x,z⟩ ⟨rfl : x = θ,hz⟩
    exact (in_cone _).mp h z (by intro e; simp [e] at hz)
  obtain ⟨U,V,u,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) op incl
  refine mem_of_superset (u.mem_nhds (a (Set.mem_singleton θ))) ?_
  intro x hx
  rw [in_cone]
  intro z hz
  let r := ‖z‖⁻¹
  have rp : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hs : r • z ∈ Metric.sphere (0 : I → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg rp.le]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne'
  have pos : dot x (cell (r • z)) < mass (r • z) := c (Set.mk_mem_prod hx (b hs))
  rw [← sub_pos,←quad_eq,star_smul,star_trivial,mulVec_smul,smul_dotProduct,
    dotProduct_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul] at pos
  rw [←sub_pos,←quad_eq]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right pos rp.le) rp.le

omit [Fintype I] in
def encode (A : Mx I) : Param I := fun p =>
  let z := (1 - A) p.1 p.2.1
  if p.2.2 then -z.im else z.re

omit [Fintype I] in
lemma decoded {A : Mx I} (ha : A.IsHermitian) : precision (encode A) = A := by
  have r (i j : I) : rawB (encode A) i j = (1 - A) i j / 2 := by
    simp only [rawB,of_apply,encode,if_false,if_true,Bool.false_eq_true,Complex.ofReal_neg]
    rw [neg_mul,sub_neg_eq_add,Complex.re_add_im]
  have e : rawB (encode A) + (rawB (encode A))ᴴ = 1-A := by
    ext i j : 1
    rw [add_apply,conjTranspose_apply,r,r,star_div₀,(isHermitian_one.sub ha).apply]
    simp only [star_ofNat]
    ring
  rw [precision,e,sub_sub_cancel]

theorem cone_covers {A : Mx I} (ha : A.PosDef) :
    encode A⁻¹ ∈ cone I ∧ (precision (encode A⁻¹))⁻¹ = A := by
  rw [cone,Set.mem_setOf_eq,decoded ha.inv.1]
  exact ⟨ha.inv,nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det _).mp ha.isUnit)⟩

#print axioms cone_open
#print axioms cone_covers
end PriorCheck.Scatter