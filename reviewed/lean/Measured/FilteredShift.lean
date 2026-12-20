import ReverseShift
import FilterBridge
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal Branch Shape
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s : ℝ} {U : J → I → ℝ}
set_option maxHeartbeats 1300000

/-- Pointwise interface for the remaining width-filter construction.
    Each correction is charged to its actual number of free slots. -/
structure Expansion (Q : (J → ℝ) → K → ℝ) (y : J → ℝ) (v : K → ℝ) (s R : ℝ) where
  n : ℕ
  B : ℕ
  b : ℕ
  A₀ : ℝ
  L : ℝ
  t : ℝ
  hn : 0 < n
  hr : 0 ≤ R
  hl : 1 ≤ L
  large : 2 ≤ A₀
  bp : 1 ≤ B
  tiny : smallScale B A₀ L t
  E : ℕ → Type
  [fin : ∀ k, Fintype (E k)]
  labels : ∀ k, E k → Label b k
  single : ∀ k, Function.Injective (labels k)
  w : ∀ k, E k → ℝ
  nn : ∀ k i, 0 ≤ w k i
  pieces : ∀ k i, Concrete n k B A₀ L R t (w k i)
  err : ℕ → ℝ
  pos : ∀ j, 0 ≤ err j
  paid : ∀ j, err j ≤ ∑' k, ∑ i, if (pieces k i).j = j then w k i else 0
  bias : Real.sqrt (∑ i, (Q y i - v i)^2) ≤ R + err 0
  jets : ∀ j : ℕ, Real.sqrt (jetEnergy Q y s (j+1)) ≤
    Real.sqrt (R^2*(1/2:ℝ)^(j+1)) + err (j+1)

lemma Expansion.budget {Q : (J → ℝ) → K → ℝ} {y : J → ℝ} {v : K → ℝ} {R : ℝ}
    (d : Expansion Q y v s R) : Summable d.err ∧ ∑' j, d.err j ≤ R := by
  letI := d.fin
  obtain ⟨l,h,c⟩ := concrete_series d.hn d.hr d.hl d.large d.bp d.tiny
    d.E d.labels d.single d.w d.nn d.pieces
  have le : l ≤ R := h.trans (mul_le_of_le_one_right d.hr
    (pow_le_one₀ (by norm_num) (by norm_num)))
  exact regroup d.E (fun k i => (d.pieces k i).j) d.w d.nn ⟨l,le,c⟩ d.pos d.paid

/-- One shift rule works simultaneously at every centre that admits the
    indicated expansion. No probabilistic covariance representation is
    asserted by this theorem. -/
theorem filtered_shift (hu : ContractiveRows U) (hs : 0 < s)
    (Q : (J → ℝ) → K → ℝ) (q : ∀ i, Poly (fun y => Q y i)) :
    ∃ T : (I → ℝ) → K → ℝ, Measurable T ∧
      ∀ (x : I → ℝ) (v : K → ℝ) (R : ℝ), Expansion Q (applyU U x) v s R →
        Integrable (fun g => ∑ i, (T (obs x s g) i-v i)^2) (law I) ∧
        (∫ g, ∑ i, (T (obs x s g) i-v i)^2 ∂law I) ≤ 8*R^2 := by
  obtain ⟨T,m,_,h⟩ := reverse_shift hu hs Q q
  refine ⟨T,m,?_⟩
  intro x v R d
  obtain ⟨sm,bd⟩ := d.budget
  have tail : Summable (fun j : ℕ => d.err (j+1)) := (summable_nat_add_iff 1).mpr sm
  have u := (sm.le_tsum 0 (fun i _ => d.pos i)).trans bd
  rw [sm.tsum_eq_zero_add] at bd
  have tl : ∑' j, d.err (j+1) ≤ R := by linarith only [bd,d.pos 0]
  apply (h x).2 v R (fun j => d.err (j+1)) d.hr (fun j => d.pos _) tail tl
  · have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) (d.bias.trans
      (add_le_add (le_refl R) u)) 2
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at b
    linarith only [b]
  intro j
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) (d.jets j) 2
  rw [Real.sq_sqrt (by unfold jetEnergy; positivity)] at b
  let a := R^2*(1/2:ℝ)^(j+1)
  have aa := Real.sq_sqrt (show 0 ≤ a by unfold a; positivity)
  have bound (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
    nlinarith only [sq_nonneg (x-y)]
  have h' := bound (Real.sqrt a) (d.err (j+1))
  rw [aa] at h'
  exact b.trans h'

#print axioms Expansion.budget
#print axioms filtered_shift
end PriorCheck.Wick