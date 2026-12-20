import SlotInversion

/-! Homogeneous polynomial evaluation of the actual projected tensor.
This is a slot-labelled identity. No conversion to shape coefficients is used. -/
namespace PriorCheck.Slot
open scoped ComplexConjugate InnerProductSpace
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

noncomputable def purePower (S : Type) [Fintype S] [DecidableEq S]
    (W : D → D → ℂ) : Tensor S D :=
  (WithLp.equiv 2 _).symm fun x => ∏ i, W (x.1 i) (x.2 i)

noncomputable def value (f : Tensor S D) (W : D → D → ℂ) : ℂ :=
  ⟪f, purePower S W⟫_ℂ

variable (alt : Bool) (m : ℕ) (f : Tensor S D)

theorem slot_expansion (W : D → D → ℂ) :
    value (project alt m Finset.univ f) W =
      ∑ s ∈ (Finset.univ : Finset S).powerset,
        ⟪f, correction alt m (purePower S W) s⟫_ℂ := by
  rw [← inner_sum, recover_projection]
  exact (cutoff alt m (Finset.univ : Finset S)).inner_orthogonalProjection_left_eq_right f _

theorem correction_norm (s : Finset S) :
    ‖correction alt m f s‖ ≤ (2:ℝ)^s.card * ‖f‖ := by
  unfold correction delta
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ s.powerset, ‖f‖ := by
      refine Finset.sum_le_sum fun t _ => ?_
      simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact project_norm alt m f t
    _ = _ := by simp [Finset.card_powerset]

theorem correction_empty : correction alt m f ∅ = f := by
  have h : project alt m ∅ f = f := project_small alt m f (by simp)
  simpa using (recover_projection alt m f ∅).trans h

theorem value_remainder (W : D → D → ℂ) :
    value (project alt m Finset.univ f) W = value f W +
      ∑ s ∈ (Finset.univ : Finset S).powerset.filter (fun s => m < s.card),
        ⟪f, correction alt m (purePower S W) s⟫_ℂ := by
  rw [slot_expansion]
  let A := (Finset.univ : Finset S).powerset
  have h : (∅ : Finset S) ∈ A := by simp [A]
  rw [← Finset.add_sum_erase A _ h, correction_empty]
  congr 1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    obtain ⟨hu,hc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_erase.mpr ⟨fun he => by simp [he] at hc, hu⟩
  · intro t ht hn
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp ht
    have hc : t.card ≤ m := le_of_not_gt fun hgt => hn (Finset.mem_filter.mpr ⟨hu,hgt⟩)
    rw [small_correction alt m _ (Finset.nonempty_iff_ne_empty.mpr hne) hc, inner_zero_right]

#print axioms value_remainder
#print axioms correction_norm
end PriorCheck.Slot
