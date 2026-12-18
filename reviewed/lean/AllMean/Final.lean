import Rate
namespace AllMean
open Finset
variable {p n s : ℕ}

/-- Every sample size, all dimensions p ≥ 2 and every sparsity 1 ≤ s ≤ p. -/
theorem complete_lower (hn : 1 ≤ n) (hp : 2 ≤ p) (hs : 1 ≤ s) (hsp : s ≤ p) :
    ∃ (r : ℝ) (k : ℕ) (f : Fin k × Fin (p/k) ↪ Fin p) (q h : ℝ),
      0 < r ∧ r^n = 1+(p:ℝ)/s ∧ 1 ≤ k ∧ k ≤ s ∧
      0 < q ∧ q < 1 ∧ (↑(p/k : ℕ) : ℝ)*q^n=1 ∧ 0<h ∧ q*h^2=1-q ∧
      (∀ pos : Signal k (p/k),
        (∑ y : Obs k (p/k) n, obsLaw q pos y) = 1 ∧
        (∀ y : Obs k (p/k) n, 0 ≤ obsLaw q pos y) ∧
        (univ.filter (fun i => pad f (target h pos) i ≠ 0)).card ≤ s ∧
        (∀ i, 0 ≤ pad f (target h pos) i) ∧
        (∀ i, (∑ y, likelihood1 (fun r : Fin k × Fin (p/k) => prob q (pos r.1) r.2) y *
          obsValue f q h y i) = pad f (target h pos) i) ∧
        (∀ u : Fin p → ℝ,
          (∑ y, likelihood1 (fun r : Fin k × Fin (p/k) => prob q (pos r.1) r.2) y *
            (∑ i, u i * (obsValue f q h y i-pad f (target h pos) i))^2) ≤ ∑ i, (u i)^2)) ∧
      (∀ g : Rule p n, ∃ pos, (s:ℝ)*(r-1)/36 ≤ paddedRisk f q h pos g) := by
  let k := min s (p/2)
  have hk : 1 ≤ k := by omega
  have hks : k ≤ s := by omega
  have hsk : s ≤ 3*k := by omega
  have hb : 2 ≤ p/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  obtain ⟨r,hr,hr'⟩ := desired_root (p:=p) hn hs
  obtain ⟨f,q,h,hq,hq',he,hh,hh',hm,hg⟩ := lower_all_dimensions hn hk hb
  refine ⟨r,k,f,q,h,hr,hr',hk,hks,hq,hq',he,hh,hh',?_,?_⟩
  · intro pos
    obtain ⟨hw,hw',hs',hz⟩ := hm pos
    exact ⟨hw,hw',hs'.trans hks,hz⟩
  · intro g
    obtain ⟨pos,hpos⟩ := hg g
    have hl : r^n ≤ 1+(p:ℝ)/k := by
      rw [hr']
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) p)
        (show 0 < (k:ℝ) by positivity) (show (k:ℝ) ≤ s by exact_mod_cast hks)
      linarith
    have e := rate_comparison hn hk hb hq hq' he hr hl
    have ea : (s:ℝ) ≤ 3*k := by exact_mod_cast hsk
    have eb : 0 ≤ 1/q-1 := by rw [sub_nonneg,le_div_iff₀ hq]; linarith
    refine ⟨pos,le_trans ?_ hpos⟩
    nlinarith [mul_le_mul_of_nonneg_left e (show 0 ≤ (s:ℝ) by positivity),
      mul_le_mul_of_nonneg_right ea eb]

#print axioms complete_lower
end AllMean
