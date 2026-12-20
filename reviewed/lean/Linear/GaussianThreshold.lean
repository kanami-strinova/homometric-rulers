import GaussianModels
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}


theorem fourth {r : ℕ} (hr : 16 ≤ r) : (r:ℝ)^4 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r h ih =>
    have p : (16:ℝ) ≤ r := by exact_mod_cast h
    have a := pow_le_pow_left₀ (show (0:ℝ) ≤ r+1 by positivity)
      (show (r:ℝ)+1 ≤ (17/16)*(r:ℝ) by linarith) 4
    rw [Nat.cast_succ,pow_succ 2 r]
    linarith only [a,ih,show 0 ≤ (r:ℝ)^4 by positivity]

lemma lower_rate {s : ℝ} (hr : 16 ≤ r) (hs : 0 < s) (hq : s^2 = 2^r) :
    (r:ℝ)^2 ≤ s ∧ rate r s ≤ 2049*((r:ℝ)+1)*s := by
  have p : (16:ℝ) ≤ r := by exact_mod_cast hr
  have k : (r:ℝ)^2 ≤ s := by
    apply le_of_sq_le_sq _ hs.le
    rw [←pow_mul,hq];exact fourth hr
  refine ⟨k,?_⟩
  unfold rate
  nlinarith [mul_pos (show 0 < (r:ℝ) by linarith) hs]

theorem ratio (C : ℝ) (hc : 0 ≤ C) {s : ℝ} (hr : 16 ≤ r)
    (hr' : 2*64*2049*C ≤ (r:ℝ)) (hs : 0 < s) (hq : s^2 = 2^r) :
    C * rate r s ≤ (2:ℝ)^r/64 := by
  have p : (16:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨k,u⟩ := lower_rate hr hs hq
  have h : C*2049*((r:ℝ)+1)*64 ≤ s := by
    nlinarith only [k, mul_le_mul_of_nonneg_right hr' (show (0:ℝ) ≤ r by positivity),
      mul_nonneg hc (show (0:ℝ) ≤ r-1 by linarith)]
  linarith only [mul_le_mul_of_nonneg_left u hc,mul_le_mul_of_nonneg_right h hs.le,hq]

def FloorChoice (j n r : ℕ) : Prop :=
  16*r^2*n ≤ j*j ∧ j*j < 16*(r+1)^2*n

/-- Squared-integer form of r = floor(j/(4 sqrt n)). -/
lemma floor_exists (j n : ℕ) (hn : 0 < n) : ∃ r, FloorChoice j n r := by
  let S := (range (j+1)).filter fun r => 16*r^2*n ≤ j*j
  have hS : S.Nonempty := ⟨0,by simp [S]⟩
  let r := S.max' hS
  obtain ⟨p,q⟩ := mem_filter.mp (max'_mem S hS)
  refine ⟨r,q,?_⟩
  by_contra! h
  have h1 : 16*(r+1)^2 ≤ 16*(r+1)^2*n :=
    Nat.le_mul_of_pos_right _ hn
  have t : r+1 < j+1 := by nlinarith
  have g : r+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr t,h⟩
  exact (Nat.not_succ_le_self r) (le_max' S _ g)

lemma floor_budgets {j : ℕ} (hn : 0 < n) (hf : FloorChoice j n r) (hr : 2 ≤ r) :
    4 ≤ j-r ∧ j-r+r=j ∧ 1+(r*r+2)*n ≤ j*j ∧ j*j ≤ 16*(r+1)^2*n := by
  have h := (Nat.le_mul_of_pos_right _ hn).trans hf.1
  have p : 4*r ≤ j := by nlinarith
  have g : 1+(r*r+2)*n ≤ j*j := by
    have u := Nat.mul_le_mul_right n (show r*r+3 ≤ 16*r^2 by nlinarith)
    nlinarith [hf.1]
  exact ⟨by omega,by omega,g,hf.2.le⟩

/-- For n=o(j²), every fixed target lower bound on r eventually holds. -/
lemma floor_big {j L : ℕ} (hf : FloorChoice j n r) (h : 16*L^2*n ≤ j*j) : L ≤ r := by
  by_contra! t
  exact Nat.not_le_of_gt hf.2 ((Nat.mul_le_mul_right n
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left t 2))).trans h)

#print axioms ratio
#print axioms floor_exists
#print axioms floor_budgets
#print axioms floor_big
end LinearCode.Gauss
