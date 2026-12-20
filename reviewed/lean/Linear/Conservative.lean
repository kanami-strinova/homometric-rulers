import GaussianDivergence
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ} {I A : Type} [Fintype I] [Fintype A]

/-- Each estimated coordinate is obtained by finite arithmetic and
comparisons directly on the observed array, without knowledge of x. -/
lemma rule_piece [Nonempty A] (v : A → Space I) (c : Bool) (q : ℝ) (n : ℕ) (i : I) :
    Piece (fun Y => rule n c v q Y i) := by
  have p (j : I) : Piece (fun Y : Space (Fin n × I) => stat c Y j) := by
    simp only [stat,div_eq_mul_inv]
    refine Piece.mul (Piece.sum Finset.univ (fun t Y => noise c (Y (t,j))) ?_) (.const _)
    intro t
    cases c
    · exact .coord (t,j)
    · exact ((Piece.coord (t,j)).sq).sub (.const 1)
  exact Piece.greedy v (stat c) p ((exists_nat_gt (16*(4*q))).choose+1) i

/-- A single finite-comparison estimator must work simultaneously for
every product-moment functional. Both output and loss are explicitly
piecewise polynomial. No unrestricted estimator on an arbitrary
extension of a functional can make this upper benchmark smaller. -/
def strictCaps (n : ℕ) (v : A → Space I) (c : Bool) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ est : Space (Fin n × I) → Space I,
    (∀ i, Piece (fun Y => est Y i)) ∧
    ∀ x, Hull v x → ∃ σ : Space I, (∀ i, 0 < σ i ∧ (σ i)^2 = 1+x i) ∧
      Piece (fun g => err (est (raw c x σ g)) x) ∧
      ∀ E : Fn (Fin n × I) → ℝ, ProductMoments E →
        E (fun g => err (est (raw c x σ g)) x) ≤ b}

abbrev strictMax (k r n : ℕ) (t : ℝ) :=
  max (sInf (strictCaps n (vertices (k:=k) (r:=r) t) false))
      (sInf (strictCaps n (vertices (k:=k) (r:=r) t) true))

lemma strict_cap {t s : ℝ} (g : Comparison k r n t s) (hs : 0 < s) (c : Bool) :
    rate r s ∈ strictCaps n (vertices (k:=k) (r:=r) t) c := by
  refine ⟨by unfold rate;positivity, rule n c (vertices t) (2^r),rule_piece _ _ _ _,?_⟩
  intro x hx
  obtain ⟨_,_,σ,hσ,d⟩ := g.2 x hx
  exact ⟨σ,hσ,Piece.loss _ _ _ _ _ _,fun _ he =>
    (d c).eval he (Piece.loss _ _ _ _ _ _) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

lemma strict_ge {v : A → Space I} {c : Bool} {E : Fn (Fin n × I) → ℝ}
    (h : (strictCaps n v c).Nonempty) (he : ProductMoments E) :
    sInf (normalCaps n v c E) ≤ sInf (strictCaps n v c) := by
  apply le_csInf h
  rintro b ⟨p,est,_,u⟩
  apply csInf_le (show BddBelow (normalCaps n v c E) from ⟨0,fun _ h => h.1⟩)
  refine ⟨p,est,?_⟩
  intro x hx
  obtain ⟨σ,hσ,_,d⟩ := u x hx
  exact ⟨σ,hσ,d E he⟩

lemma strict_upper {t s : ℝ} (g : Comparison k r n t s) (hs : 0 < s) :
    strictMax k r n t ≤ rate r s :=
  max_le (csInf_le ⟨0,fun _ h => h.1⟩ (strict_cap g hs _))
    (csInf_le ⟨0,fun _ h => h.1⟩ (strict_cap g hs _))

/-- The separation still holds with the stronger, uniform benchmark.
The multiplicative statement does not divide by the Gaussian risk. -/
theorem strict_diverges (C : ℝ) (hc : 0 ≤ C) :
    ∃ L : ℕ, ∀ j n : ℕ, 0 < n → 16*L^2*n ≤ j*j →
      ∃ (k r : ℕ) (t s : ℝ), k+r = j ∧ FloorChoice j n r ∧
        0 < t ∧ t^2*2^r = dim k r-2 ∧ 0 < s ∧ s^2 = 2^r ∧
        Hard k r n t ∧ Comparison k r n t s ∧
        C * strictMax k r n t ≤ meanRisk k r n t ∧
        s/(64*2049*((r:ℝ)+1)) * strictMax k r n t ≤ meanRisk k r n t := by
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
  have ub := strict_upper g hs
  refine ⟨j-r,r,t,s,e,hf,ht,he,hs,hq,f,g,
    (mul_le_mul_of_nonneg_left ub hc).trans
      ((ratio C hc hr he' hs hq).trans (mean_bound f g)),?_⟩
  refine le_trans ?_ (mean_bound f g)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),← hq]
  linarith only [mul_le_mul_of_nonneg_left (ub.trans (lower_rate hr hs hq).2) hs.le]

#print axioms rule_piece
#print axioms strict_ge
#print axioms strict_diverges
end LinearCode.Gauss
