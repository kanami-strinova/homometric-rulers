import Enlarge
open Finset
noncomputable section
namespace Ranking.Thickening
variable {I ι : Type} [Fintype I] {Ω : ι → Type}
variable {P : ∀ u, Arr I → Law (Ω u)} {K C : Set (Arr I)}
variable {x y z : ι} {B R a b : ι → ℝ} {F : ℕ → ℝ}
variable {d c J T D old later r σ H : ℝ} {i m n : ℕ}

/-- Use the unperturbed stage with zero thickening charge, and derive
    the perturbed stage directly from the marginal distribution assumptions.
    The sample space and observation model can vary with the experiment. -/
theorem enlarge_stage
    (s : Stage B x y z F d c J T i m n a b old later 0)
    (hd : 0 < d) (hc : 0 < c) (hj : 0 < J)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 < σ) (hh : 0 ≤ H)
    (zero : 0 ∈ C) (aK : ∀ v ∈ K, energy v ≤ d/16) (aC : ∀ v ∈ C, energy v ≤ d)
    (obs : ∀ u, Observed (P u) K C d (radius r (w c J (m-1)) σ H) σ H)
    (lo : ∀ u, least (P u) K (B u))
    (hi : ∀ u, least (P u) (enlarge K C (radius r (w c J (m-1)) σ H)) (R u)) :
    Stage R x y z F d c J T i m n a b old later (w c J (m-1)) := by
  have hw : 0 < w c J (m-1) := by unfold w; positivity
  have h (u) := minimax_change hd hr hr' hs hh hw zero aK aC (obs u) (lo u) (hi u)
  refine ⟨s.hardX,s.hardY,s.easyY,s.zeroY,s.easyZ,s.easyZ',
    fun u => (s.partA u).trans (h u).1,fun u => (s.partB u).trans (h u).1,
    ?_,s.past,s.future,le_rfl⟩
  intro u
  refine (h u).2.trans ?_
  linarith only [s.combine u]

theorem ordering_after
    (s : Stage B x y z F d c J T i m n a b old later 0)
    (hd : 0 < d) (hc : 0 < c)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 < σ) (hh : 0 ≤ H)
    (zero : 0 ∈ C) (aK : ∀ v ∈ K, energy v ≤ d/16) (aC : ∀ v ∈ C, energy v ≤ d)
    (obs : ∀ u, Observed (P u) K C d (radius r (w c J (m-1)) σ H) σ H)
    (lo : ∀ u, least (P u) K (B u))
    (hi : ∀ u, least (P u) (enlarge K C (radius r (w c J (m-1)) σ H)) (R u))
    (hD : 1 ≤ D) (hT : 50*D ≤ T) (hj : J = 100*T^2)
    (hi' : i < m) (hn : 0 < n)
    (cost : J^i*(∑ j ∈ range i, F j) ≤ (n:ℝ)) :
    D*R y < R x ∧ D*R z < R y := by
  have jp : 0 < J := by nlinarith
  exact ordering (enlarge_stage s hd hc jp hr hr' hs hh zero aK aC obs lo hi)
    hd hc hD hT hj hi' hn cost

#print axioms enlarge_stage
#print axioms ordering_after
end Ranking.Thickening
