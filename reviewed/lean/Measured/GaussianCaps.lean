import MeanLaw
open MeasureTheory Finset
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law
variable {I A : Type} [Fintype I] [Fintype A]
variable {k r n : ℕ} {t s : ℝ}

/-- The two arrays of observations are obtained from independent standard
normal coordinates by a shift or positive coordinatewise scaling. -/
def experiment (n : ℕ) (v : A → Space I) (c : Bool) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ est : Est n I, Measurable est ∧
    ∀ x, Hull v x → ∃ σ : Space I, (∀ i, 0 < σ i ∧ (σ i)^2 = 1+x i) ∧
      cap (law (Fin n × I)) (fun g => err (est (raw c x σ g)) x) b}

abbrev risk (k r n : ℕ) (t : ℝ) (c : Bool) :=
  sInf (experiment n (vertices (k:=k) (r:=r) t) c)
abbrev benchmark (k r n : ℕ) (t : ℝ) :=
  max (risk k r n t false) (risk k r n t true)

theorem actual_estimator (g : Comparison k r n t s) (hs : 0 < s) (c : Bool) :
    rate r s ∈ experiment n (vertices (k:=k) (r:=r) t) c := by
  refine ⟨by unfold rate; positivity,rule n c (vertices t) (2^r),?_,?_⟩
  · exact measurable_pi_lambda _ fun i => piece_measurable (rule_piece _ _ _ _ i)
  · intro x hx
    obtain ⟨_,_,σ,hσ,d⟩ := g.2 x hx
    exact ⟨σ,hσ,actual_bound (Piece.loss _ _ _ _ _ _) (fun _ =>
      sum_nonneg fun _ _ => sq_nonneg _) (d c)⟩

theorem normal_upper (g : Comparison k r n t s) (hs : 0 < s) :
    benchmark k r n t ≤ rate r s :=
  max_le (csInf_le ⟨0,fun _ h => h.1⟩ (actual_estimator g hs _))
    (csInf_le ⟨0,fun _ h => h.1⟩ (actual_estimator g hs _))

theorem separated (hr : 16 ≤ r) (hs : 0 < s) (hq : s^2 = 2^r)
    (h : Hard k r n t) (g : Comparison k r n t s) :
    s/(64*2049*((r:ℝ)+1)) * benchmark k r n t ≤ means k r n t := by
  refine le_trans ?_ (means_lower h g)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),← hq]
  linarith only [mul_le_mul_of_nonneg_left
    ((normal_upper g hs).trans (lower_rate hr hs hq).2) hs.le]

#print axioms actual_estimator
#print axioms separated
end LinearCode.Gauss.Normal