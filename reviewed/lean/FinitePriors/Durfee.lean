import Triangle
open Finset Classical
noncomputable section
namespace PriorCheck
variable {b : ℕ}

/-- Use zero-based indexing. A lambda i = lambda_i + b - (i+1). -/
def A (lam : Fin b → ℕ) (i : Fin b) : ℕ := lam i + b - (i.val+1)

def area (lam : Fin b → ℕ) := ∑ i, lam i
def above (lam : Fin b → ℕ) := univ.filter fun i => b ≤ A lam i
def side (lam : Fin b → ℕ) := (above lam).card

lemma side_formula (lam : Fin b → ℕ) :
    side lam = (univ.filter fun i : Fin b => i.val+1 ≤ lam i).card := by
  unfold side above A
  congr 1
  ext i
  simp only [mem_filter, mem_univ,true_and]
  omega

/-- Weighted Leibniz expansion. All weights are allowed, including
    the ordinary permutation signs with the order of columns reversed. -/
def minorSum (lam : Fin b → ℕ) (m : ℕ) (w : (Fin b → Fin b) → ℝ) : ℝ :=
  ∑ p : Fin b → Fin b, if Function.Bijective p then
    w p * ∏ j, K (b-m) (A lam (p j)) j.val else 0

lemma forced_columns (lam : Fin b → ℕ) {m : ℕ} (hm : m ≤ b)
    (w : (Fin b → Fin b) → ℝ) (nonzero : minorSum lam m w ≠ 0) :
    ∃ T : Finset (Fin b), T.card = m ∧ Disjoint (above lam) T ∧
        ∀ i ∈ T, b-m ≤ A lam i := by
  obtain ⟨p, _, h⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  by_cases hp : Function.Bijective p
  · rw [if_pos hp] at h
    have hn := prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
    let col : Fin m → Fin b := fun j => ⟨b-m+j.val,by omega⟩
    have ci : Function.Injective col := by
      intro i j e
      have d : b-m+i.val = b-m+j.val := congrArg Fin.val e
      exact Fin.ext (by omega)
    have eq (j : Fin m) : A lam (p (col j)) = (col j).val := by
      have t := hn (col j) (mem_univ _)
      rw [high_column (by exact Nat.le_add_right _ _ : b-m ≤ (col j).val)] at t
      exact by_contra fun e => t (if_neg e)
    refine ⟨univ.image (p ∘ col), ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (hp.1.comp ci), card_univ,Fintype.card_fin]
    · refine disjoint_left.mpr ?_
      intro i hi hit
      obtain ⟨j, _, rfl⟩ := mem_image.mp hit
      have high := (mem_filter.mp hi).2
      change b ≤ A lam (p (col j)) at high
      rw [eq] at high
      exact (not_le_of_gt (col j).isLt) high
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (Nat.le_add_right (b-m) j.val).trans (eq j).symm.le
  · exact False.elim (h (if_neg hp))

lemma area_lower (lam : Fin b → ℕ) (mono : Antitone lam) (S : Finset (Fin b))
    (m r : ℕ) (hs : S.card = r + m) (cut : ∀ i ∈ S, b-m ≤ A lam i) :
    r * (m+r) ≤ area lam := by
  by_cases empty : S.Nonempty
  · let t := S.max' empty
    have top : t ∈ S := S.max'_mem empty
    have hi := cut t top
    unfold A at hi
    have hc : S.card ≤ t.val + 1 := by
      rw [← card_range (t.val+1)]
      apply card_le_card_of_injOn Fin.val
      · intro i h
        rw [mem_range]
        exact Nat.lt_succ_of_le (S.le_max' i h)
      · exact fun _ _ _ _ e => Fin.ext e
    have bound : r ≤ lam t := by omega
    calc
      _ = ∑ _i ∈ S, r := by simp [hs]; ring
      _ ≤ ∑ i ∈ S, lam i := sum_le_sum fun i h => bound.trans (mono (S.le_max' i h))
      _ ≤ area lam := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  · have he := not_nonempty_iff_eq_empty.mp empty
    simp [he] at hs
    simp [show r = 0 by omega]

/-- Support for the minor in the Durfee lemma. This is uniform in the
    truncation level, number of rows, and all weights. -/
theorem durfee_minor (lam : Fin b → ℕ) (mono : Antitone lam)
    {m : ℕ} (hm : m ≤ b) (w : (Fin b → Fin b) → ℝ)
    (nonzero : minorSum lam m w ≠ 0) :
    side lam * (m + side lam) ≤ area lam := by
  obtain ⟨T, card, hd, cut⟩ := forced_columns lam hm w nonzero
  apply area_lower lam mono (above lam ∪ T) m
  · rw [card_union_of_disjoint hd, card]; rfl
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact (Nat.sub_le _ _).trans (mem_filter.mp h).2
    · exact cut i h

lemma side_positive (lam : Fin b → ℕ) (mono : Antitone lam) (pos : 0 < area lam) :
    0 < side lam := by
  obtain ⟨i, _, h⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, lam i) ≠ 0 from pos.ne')
  let z : Fin b := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  rw [side_formula]
  have hi : lam i ≤ lam z := mono (show z ≤ i from Nat.zero_le _)
  exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, (Nat.pos_of_ne_zero h).trans_le hi⟩⟩

theorem rate_bound (lam : Fin b → ℕ) (mono : Antitone lam)
    {n k : ℕ} (hm : n / 32 ≤ b) (w : (Fin b → Fin b) → ℝ)
    (nonzero : minorSum lam (n/32) w ≠ 0)
    (pos : 0 < area lam) (hk : area lam ≤ k) :
    n * side lam ≤ 32 * k ∧ n / 32 < area lam := by
  have hs := side_positive lam mono pos
  have d := durfee_minor lam mono hm w nonzero
  have e : n / 32 + side lam ≤ area lam :=
    (Nat.le_mul_of_pos_left _ hs).trans d
  refine ⟨?_,by omega⟩
  calc
    _ ≤ (32 * (n/32 + side lam)) * side lam := Nat.mul_le_mul_right _ (by omega)
    _ = 32 * (side lam * (n / 32 + side lam)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (d.trans hk)

end PriorCheck

