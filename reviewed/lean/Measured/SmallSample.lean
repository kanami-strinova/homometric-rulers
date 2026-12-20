import PositiveRisk
open Finset MeasureTheory Filter
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law

def body (k r : ℕ) (t : ℝ) : Set (Space (Coord k r)) :=
  {x | Hull (vertices t) x}

def factor (r : ℕ) : ℝ := Real.sqrt (2^r)/(64*2049*((r:ℝ)+1))

def result (j n k r : ℕ) (t : ℝ) : Prop :=
  k+r = j ∧ FloorChoice j n r ∧
  Fintype.card (Coord k r) = 2^j*(2^j-1) ∧
  0 < t ∧ t^2*2^r = dim k r-2 ∧
  IsCompact (body k r t) ∧ Convex ℝ (body k r t) ∧ 0 ∈ body k r t ∧
  (∀ x ∈ body k r t, ∀ i, 1/2 ≤ 1+x i ∧ 1+x i ≤ 3/2) ∧
  (2:ℝ)^r/64 ≤ means k r n t ∧ 0 < benchmark k r n t ∧
  benchmark k r n t ≤ rate r (Real.sqrt (2^r)) ∧
  factor r ≤ means k r n t / benchmark k r n t

theorem finite_sample (j n : ℕ) (hn : 0 < n) (small : 16*16^2*n ≤ j*j) :
    ∃ k r t, result j n k r t := by
  obtain ⟨r,hf⟩ := floor_exists j n hn
  have hr : 16 ≤ r := floor_big hf small
  obtain ⟨hk,e,a,b⟩ := floor_budgets hn hf (by omega)
  obtain ⟨t,s,ht,he,hs,hq,f,g⟩ := triple hk (r:=r) (by omega) hn
    (by rw [e];exact a) (by rw [e];exact b)
  have root : Real.sqrt (2^r) = s := by rw [← hq,Real.sqrt_sq hs.le]
  have p := benchmark_pos f g hs
  refine ⟨j-r,r,t,e,hf,by rw [coordinates,e],ht,he,hull_compact _,hull_convex _,
    g.1,?_,means_lower f g,p,by rw [root];exact normal_upper g hs,?_⟩
  · intro x hx i
    have bounds := abs_le.mp ((g.2 x hx).1 i)
    constructor <;> linarith
  · rw [le_div_iff₀ p,factor,root]
    exact separated hr hs hq f g

lemma factor_lower (r : ℕ) (hr : 16 ≤ r) : (r:ℝ)/(2*64*2049) ≤ factor r := by
  have hi := (lower_rate hr (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 2^r))
    (Real.sq_sqrt (by positivity))).1
  unfold factor
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a : (16:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith only [hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (show (0:ℝ) ≤ r-1 by linarith)]

lemma eventual_small {n : ℕ → ℕ}
    (h : Tendsto (fun j => (n j:ℝ)/(j:ℝ)^2) atTop (nhds 0)) (L : ℕ) :
    ∀ᶠ j in atTop, 16*L^2*n j ≤ j*j := by
  have d : 0 < (16:ℝ)*L^2+1 := by positivity
  filter_upwards [h.eventually (gt_mem_nhds (one_div_pos.mpr d)),eventually_gt_atTop 0] with j v hj
  change (n j:ℝ)/(j:ℝ)^2 < 1 / (16*(L:ℝ)^2+1) at v
  rw [div_lt_div_iff₀ (by positivity) d] at v
  have u : 16*(L:ℝ)^2*(n j:ℝ) ≤ (j:ℝ)*j := by nlinarith
  exact_mod_cast u

/-- The bound tends to infinity for any positive integer sample sequence
with n(j)/j² tending to zero. The denominators are strictly positive. -/
theorem small_sample (n : ℕ → ℕ) (hn : ∀ j, 0 < n j)
    (h : Tendsto (fun j => (n j:ℝ)/(j:ℝ)^2) atTop (nhds 0)) :
    ∃ (k r : ℕ → ℕ) (t : ℕ → ℝ),
      (∀ᶠ j in atTop, result j (n j) (k j) (r j) (t j)) ∧
      Tendsto (fun j => factor (r j)) atTop atTop ∧
      Tendsto (fun j => means (k j) (r j) (n j) (t j) /
        benchmark (k j) (r j) (n j) (t j)) atTop atTop := by
  classical
  have each (j : ℕ) : ∃ k r t, 16*16^2*n j ≤ j*j → result j (n j) k r t := by
    by_cases e : 16*16^2*n j ≤ j*j
    · obtain ⟨k,r,t,p⟩ := finite_sample j _ (hn j) e
      exact ⟨k,r,t,fun _ => p⟩
    exact ⟨0,0,0,fun h => (e h).elim⟩
  choose k r t p using each
  have ev : ∀ᶠ j in atTop, result j (n j) (k j) (r j) (t j) :=
    (eventual_small h 16).mono fun j e => p j e
  have lim : Tendsto (fun j => factor (r j)) atTop atTop := by
    apply tendsto_atTop.2
    intro C
    obtain ⟨u,hu⟩ := exists_nat_gt (C*(2*64*2049))
    filter_upwards [ev,eventual_small h (u+16)] with j v hj
    have q := floor_big v.2.1 hj
    refine le_trans ?_ (factor_lower _ (show 16 ≤ r j by omega))
    rw [le_div_iff₀ (by positivity)]
    exact hu.le.trans (by exact_mod_cast (show u ≤ r j by omega))
  refine ⟨k,r,t,ev,lim,tendsto_atTop_mono' _ ?_ lim⟩
  filter_upwards [ev] with j v
  exact v.2.2.2.2.2.2.2.2.2.2.2.2

#print axioms finite_sample
#print axioms small_sample
end LinearCode.Gauss.Normal