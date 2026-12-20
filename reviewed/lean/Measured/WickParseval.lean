import NormalHermite
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {s : ℝ} {f : Fn I}
set_option maxHeartbeats 800000

lemma exact_slice (a : Idx I) : a ∈ slice I (degree a) := by
  have h := word_count a rfl
  have hp : (0:ℝ) < (degree a).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn : 0 < Fintype.card {w : Word I (degree a) // hist w = a} := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,Nat.cast_zero,zero_mul] at h
    linarith
  obtain ⟨w,hw⟩ := Fintype.card_pos_iff.mp hn
  exact mem_image.mpr ⟨w,mem_univ _,hw⟩

/-- In positive degrees the Bessel bound is attained for every polynomial. -/
theorem poly_parseval (hs : 0 < s) (p : Poly f) :
    Summable (fun j : ℕ => expense s f (j+1)) ∧
    (∫ x, (f x - expectation f)^2 ∂law I) = ∑' j : ℕ, expense s f (j+1) := by
  obtain ⟨u,b⟩ := bessel_series hs (measurable_poly p) (poly_int (p.pow 2)) (expectation f)
  refine ⟨u,le_antisymm ?_ b⟩
  obtain ⟨S,c,z,h⟩ := represent (span 1 p)
  let U := (S.erase 0).image fun a => degree a-1
  have sub : S.erase 0 ⊆ U.biUnion (fun j => slice I (j+1)) := by
    intro a ha
    have pos := pos_deg a (mem_erase.mp ha).1
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ ha,by
      rw [Nat.sub_add_cancel pos];exact exact_slice a⟩
  have eq (a : Idx I) (ha : a ∈ S.erase 0) :
      (coeffW a f)^2 / fac a = c a ^ 2 * fac a := by
    have e : coeffW a f = c a * fac a := by
      rw [h,coeffW]
      simp_rw [mul_comm (Wp 1 a _)]
      exact (fourier (law_moments I) S c a).trans (if_pos (mem_erase.mp ha).2)
    rw [e,mul_pow]
    have := fac_pos a
    field_simp
    ring
  refine le_trans ?_ (u.sum_le_tsum U (fun j _ => by unfold expense; positivity))
  simp only [expense_as_sum hs]
  rw [← sum_biUnion (slice_disjoint U)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => div_nonneg (sq_nonneg _) (fac_pos a).le))
  change expectation (fun x => (f x - expectation f)^2) ≤ _
  rw [sum_congr rfl eq,h,variance (law_moments I) z]

#print axioms poly_parseval
end PriorCheck.Wick