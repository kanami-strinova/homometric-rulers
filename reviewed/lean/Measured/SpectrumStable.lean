import SpectrumCut

namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
variable (alt : Bool) {m : ℕ} (s : Finset S)

noncomputable def partialRaw (m : ℕ) : Module.End ℂ (Tensor S D) where
  toFun := raw alt m s
  map_add' f g := by simp only [raw,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [raw,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

theorem orth_average (c : S → Fin m) {f : Tensor S D}
    (hf : f ∈ (LinearMap.range (partialRaw alt s m))ᗮ) : average alt s c f = 0 := by
  have he : ⟪f,raw alt m s f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hf _ ⟨f,rfl⟩
  have h := congrArg Complex.re he
  rw [raw_average,inner_sum,Complex.re_sum,Complex.zero_re] at h
  have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => average_pos alt s z f)).mp h
    c (Finset.mem_univ _)
  have hnorm := average_square alt s c f
  rw [hc,mul_zero,sq_eq_zero_iff,norm_eq_zero] at hnorm
  exact hnorm

theorem stable_image (c : S → Fin m) {g : Tensor S D}
    (hg : ∀ p ∈ fixers s c, act alt p g = g) :
    g ∈ LinearMap.range (partialRaw alt s m) := by
  rw [← (LinearMap.range (partialRaw alt s m : Module.End ℂ (Tensor S D))).orthogonal_orthogonal]
  intro f hf
  have h : ⟪average alt s c f,g⟫_ℂ = (fixers s c).card • ⟪f,g⟫_ℂ := by
    rw [average,sum_inner,← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp => by rw [act_inner,hg _ (fixers_inv s c hp)]
  rw [orth_average alt s c hf,inner_zero_left,nsmul_eq_mul] at h
  have hn : ((fixers s c).card:ℂ) ≠ 0 := by exact_mod_cast (fixers_pos s c).ne'
  exact (mul_eq_zero.mp h.symm).resolve_left hn

theorem image_nesting {t : Finset S} (hst : s ⊆ t) (m : ℕ) :
    LinearMap.range (partialRaw alt t m : Module.End ℂ (Tensor S D)) ≤
      LinearMap.range (partialRaw alt s m) := by
  rintro _ ⟨f,rfl⟩
  change raw alt m t f ∈ _
  rw [raw_average]
  refine Submodule.sum_mem _ fun c _ => stable_image alt s c (fun p hp => ?_)
  obtain ⟨h,hc⟩ := Finset.mem_filter.mp hp
  exact average_fixed alt t c (Finset.mem_filter.mpr
    ⟨slot_mem.mpr fun i hi => slot_mem.mp h i (fun his => hi (hst his)),hc⟩) f

#print axioms stable_image
#print axioms image_nesting
end PriorCheck.Slot
