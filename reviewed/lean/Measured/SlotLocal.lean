import SlotEvaluation

/-! The correction acts only in the chosen slots. -/
namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

abbrev Index (S D : Type) := (S → D) × (S → D)

noncomputable def diag (d : Index S D → ℂ) : Tensor S D →ₗ[ℂ] Tensor S D where
  toFun f := (WithLp.equiv 2 _).symm fun x => d x * f x
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_left_comm (d x) c (f x)

theorem diag_adj (d : Index S D → ℂ) (f g : Tensor S D) :
    ⟪diag d f, g⟫_ℂ = ⟪f, diag (star d) g⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  change g x * star (d x * f x) = (star (d x) * g x) * star (f x)
  rw [star_mul]
  ac_rfl

def LocalTo (s : Finset S) (d : Index S D → ℂ) : Prop :=
  ∀ b ⊆ s, ∀ p ∈ subgroupSlots b, ∀ u v : S → D, d (u ∘ p, v) = d (u, v)

variable (alt : Bool) (m : ℕ) {s : Finset S} {d : Index S D → ℂ}

theorem diag_mem (h : LocalTo s d) {f : Tensor S D} (hf : f ∈ cutoff alt m s) :
    diag d f ∈ cutoff alt m s := by
  intro b hb hc u v
  rw [← mul_zero (d (u,v)), ← hf b hb hc u v]
  unfold test
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  change weight alt p * (d (u ∘ p,v) * f (u ∘ p,v)) = _
  rw [h b hb p hp, mul_left_comm]

theorem proj_diag (h : LocalTo s d) (f : Tensor S D) :
    project alt m s (diag d f) = diag d (project alt m s f) := by
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (diag_mem alt m h (project_mem alt m f s)) ?_
  intro g hg
  have h' : LocalTo s (star d) := fun b hb p hp u v => congrArg star (h b hb p hp u v)
  rw [← map_sub, diag_adj]
  exact (cutoff alt m s).orthogonalProjection_inner_eq_zero f _ (diag_mem alt m h' hg)

noncomputable def part (s : Finset S) (W : D → D → ℂ) (x : Index S D) : ℂ :=
  ∏ i ∈ s, W (x.1 i) (x.2 i)

noncomputable def slotPower (s : Finset S) (W : D → D → ℂ) : Tensor S D :=
  (WithLp.equiv 2 _).symm (part s W)

theorem local_correction (s : Finset S) (W : D → D → ℂ) :
    correction alt m (purePower S W) s =
      diag (part sᶜ W) (correction alt m (slotPower s W) s) := by
  have h : purePower S W = diag (part sᶜ W) (slotPower s W) := by
    ext x
    exact (Finset.prod_compl_mul_prod s (fun i => W (x.1 i) (x.2 i))).symm
  rw [h]
  unfold correction delta
  rw [map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_smul]
  dsimp only
  congr 1
  apply proj_diag
  intro b hb p hp u v
  refine Finset.prod_congr rfl fun i hi => ?_
  have hn : i ∉ b := fun hbi => Finset.mem_compl.mp hi (Finset.mem_powerset.mp ht (hb hbi))
  simp [(Finset.mem_filter.mp hp).2 i hn]

theorem slot_translation (f : Tensor S D) (W : D → D → ℂ) :
    value (project alt m Finset.univ f) W = value f W +
      ∑ s ∈ (Finset.univ : Finset S).powerset.filter (fun s => m < s.card),
        ⟪f, diag (part sᶜ W) (correction alt m (slotPower s W) s)⟫_ℂ := by
  rw [value_remainder]
  simp_rw [local_correction]

#print axioms slot_translation
#print axioms local_correction
end PriorCheck.Slot
