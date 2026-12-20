import GaussianMinimax
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}

abbrev meanRisk (k r n : ℕ) (t : ℝ) :=
  sInf (meanCaps n (vertices (k:=k) (r:=r) t))

abbrev maxRisk (k r n : ℕ) (t : ℝ) (E : Fn (Fin n × Coord k r) → ℝ) :=
  max (sInf (normalCaps n (vertices (k:=k) (r:=r) t) false E))
      (sInf (normalCaps n (vertices (k:=k) (r:=r) t) true E))

theorem quantitative {s t : ℝ} (hr : 16 ≤ r) (hs : 0 < s) (hq : s^2 = 2^r)
    (f : Hard k r n t) (g : Comparison k r n t s)
    {E : Fn (Fin n × Coord k r) → ℝ} (he : ProductMoments E) :
    s/(64*2049*((r:ℝ)+1)) * maxRisk k r n t E ≤ meanRisk k r n t := by
  have h : maxRisk k r n t E ≤ rate r s :=
    max_le (normal_bound g hs he _) (normal_bound g hs he _)
  refine le_trans ?_ (mean_bound f g)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← hq]
  linarith only [mul_le_mul_of_nonneg_left (h.trans (lower_rate hr hs hq).2) hs.le]

/-- Uniform form of the separation. The sample bound involving L is valid
eventually for every fixed L if n = o(j²). The comparison is multiplicative,
so no cancellation of a possibly vanishing denominator is used. -/
theorem diverges (C : ℝ) (hc : 0 ≤ C) :
    ∃ L : ℕ, ∀ j n : ℕ, 0 < n → 16*L^2*n ≤ j*j →
      ∃ (k r : ℕ) (t s : ℝ), k+r = j ∧ FloorChoice j n r ∧
        0 < t ∧ t^2*2^r = dim k r-2 ∧ 0 < s ∧ s^2 = 2^r ∧
        Hard k r n t ∧ Comparison k r n t s ∧
        ∀ (E : Fn (Fin n × Coord k r) → ℝ), ProductMoments E →
          C * maxRisk k r n t E ≤ meanRisk k r n t ∧
          s/(64*2049*((r:ℝ)+1)) * maxRisk k r n t E ≤ meanRisk k r n t := by
  obtain ⟨u,hu⟩ := exists_nat_gt (2*64*2049*C)
  refine ⟨u+16,?_⟩
  intro j n hn h
  obtain ⟨r,hf⟩ := floor_exists j n hn
  have hL := floor_big hf h
  have hr : 16 ≤ r := by omega
  have he' : 2*64*2049*C ≤ (r:ℝ) :=
    hu.le.trans (by exact_mod_cast (show u ≤ r by omega))
  obtain ⟨hk,e,a,b⟩ := floor_budgets hn hf (by omega)
  obtain ⟨t,s,ht,he,hs,hq,f,g⟩ := triple hk (r:=r) (by omega) hn
    (by rw [e];exact a) (by rw [e];exact b)
  refine ⟨j-r,r,t,s,e,hf,ht,he,hs,hq,f,g,?_⟩
  intro E hE
  have ub : maxRisk (j-r) r n t E ≤ rate r s :=
    max_le (normal_bound g hs hE _) (normal_bound g hs hE _)
  exact ⟨(mul_le_mul_of_nonneg_left ub hc).trans
    ((ratio C hc hr he' hs hq).trans (mean_bound f g)),quantitative hr hs hq f g hE⟩

#print axioms quantitative
#print axioms diverges
end LinearCode.Gauss
