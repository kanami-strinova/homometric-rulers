import RowBound

open Finset Joint.Runs
noncomputable section
namespace Lower

def omegaW (d h : ℕ) : ℝ := if h=0 then d else 2*((d:ℝ)-h)
def total (d : ℕ) (u : ℕ → ℝ) := ∑ h ∈ range d, omegaW d h * u h
def Attained (A : Finset ℤ) (d : ℕ) (δ : ℝ) (u : ℕ → ℝ) :=
  ∀ h < d, Optimal A δ h (u h)

lemma total_loss (d : ℕ) (u : ℕ → ℝ) (hd : 0 < d) : total d u = (d:ℝ)^2 * loss d u := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  unfold total loss Pos
  rw [← add_sum_erase _ _ (mem_range.mpr hd), mul_add,mul_sum]
  congr 1
  · simp only [omegaW,if_true]
    field_simp; ring
  · refine sum_congr rfl fun i hi => ?_
    simp only [omegaW,if_neg (mem_erase.mp hi).1, wt]
    field_simp

lemma w_bounds {h d : ℕ} (hh : h < d) :
    0 < omegaW d h ∧ omegaW d h ≤ 2*((d:ℝ)-h) ∧ omegaW d h ≤ 2*(d:ℝ) := by
  have x : (h:ℝ) < d := by exact_mod_cast hh
  have hp : (0:ℝ) ≤ h := by positivity
  unfold omegaW
  split
  · subst h;push_cast at *;constructor <;> first | linarith | constructor <;> linarith
  · exact ⟨by linarith,le_rfl,by linarith⟩

variable {A B : Finset ℤ} {d : ℕ} {δ : ℝ} {u v : ℕ → ℝ}

lemma opt_nn (hn : 0 ≤ δ) (hu : δ ≤ 1) (au : Attained A d δ u) {h : ℕ} (hh : h < d) :
    0 ≤ u h := by
  obtain ⟨W,_,e⟩ := (au h hh).1
  rw [←e]
  exact risk_nonneg _ hn hu _

/-- Selected lags need only have up to M isolated pairs. -/
theorem numerator (hn : 0 ≤ δ) (hu : δ ≤ 1) (au : Attained A d δ u)
    (J : Finset ℕ) {p K M : ℝ} (kp : 0 < K) (pp : 0 < p) (mp : 0 < M)
    (abundant : (d:ℝ) ≤ K*p*J.card)
    (good : ∀ h ∈ J, 0 < h ∧ 2*h ≤ d ∧ Isolated A h ∧
      0 < (bin A h).card ∧ ((bin A h).card:ℝ) ≤ M) :
    (d:ℝ)^2 ≤ K*p*M*total d u := by
  have sub : J ⊆ range d := by
    intro i hi
    obtain ⟨h1,h2,_⟩ := good i hi
    rw [mem_range];omega
  have sum : ∑ _h ∈ J, (d:ℝ) ≤ M * total d u := by
    unfold total
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · apply sum_le_sum
      intro h hh
      obtain ⟨hp,hd,iso,m,mb⟩ := good h hh
      have e := unique (au h (by omega)) (isolated_exact iso hp hn hu m)
      have hw : (d:ℝ) ≤ omegaW d h := by
        rw [omegaW,if_neg (by omega)]
        have ht : (2:ℝ)*h ≤ d := by exact_mod_cast hd
        linarith
      have ph : (0:ℝ) < (bin A h).card := by exact_mod_cast m
      rw [e,mul_one_div,← mul_div_assoc,le_div_iff₀ ph,mul_comm M]
      exact mul_le_mul hw mb ph.le (w_bounds (by omega : h<d)).1.le
    · intro h hh _
      exact mul_nonneg mp.le (mul_nonneg (w_bounds (mem_range.mp hh)).1.le
        (opt_nn hn hu au (mem_range.mp hh)))
  rw [sum_const,nsmul_eq_mul] at sum
  linarith only [mul_le_mul_of_nonneg_right abundant (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left sum (mul_pos kp pp).le]

/-- Nonrare lags include the terminal margin, where the available number of
    pairs may decrease proportionally to the distance from the far end. -/
theorem ordinary {C n : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (av : Attained B d δ v)
    (cp : 0 < C) (np : 0 < n) {h : ℕ} (hh : h < d)
    (mass : ((d:ℝ)-h)*n ≤ C*d*(bin B h).card) :
    n*(omegaW d h * v h) ≤ 16*C*d := by
  have hp : (h:ℝ) < d := by exact_mod_cast hh
  have mp : 0 < (bin B h).card := by
    by_contra bad
    rw [show (bin B h).card = 0 by omega, Nat.cast_zero,mul_zero] at mass
    exact (not_lt.mpr mass) (mul_pos (sub_pos.mpr hp) np)
  have sv := trivial_bound B hn hu (av h hh) mp
  have a := mul_le_mul_of_nonneg_right (w_bounds hh).2.1 (opt_nn hn hu av hh)
  linarith only [mul_le_mul_of_nonneg_left a np.le,
    mul_le_mul_of_nonneg_right mass (opt_nn hn hu av hh),
    mul_le_mul_of_nonneg_left sv (show 0 ≤ C*d by positivity)]

def Dconst (C : ℝ) := 48*C + 4*129^2

/-- No uniform positive lower bound on the coverage of the last lags is
    required. Rare lag bounds are supplied by the two-endpoint estimator. -/
theorem denominator (hn : 0 ≤ δ) (hu : δ ≤ 1) (av : Attained B d δ v)
    (R : Finset ℕ) {C n p M : ℝ} (cp : 0 < C) (pp : 0 < p) (mp : 0 < M)
    (mp' : M ≤ p) (scale : n = p*M^4) (small : p*R.card ≤ d)
    (mass : ∀ h < d, h ∉ R → ((d:ℝ)-h)*n ≤ C*d*(bin B h).card)
    (rare : ∀ h < d, h ∈ R → v h ≤ 2*129^2/M^4 + 16*C*M/n) :
    n*total d v ≤ Dconst C*d^2 := by
  have np : 0 < n := by rw [scale]; positivity
  let L := (4*129^2 + 32*C)*p*d
  have lp : 0 ≤ L := by unfold L; positivity
  have b : n*total d v ≤ ∑ h ∈ range d, (16*C*d + if h ∈ R then L else 0) := by
    unfold total
    rw [mul_sum]
    apply sum_le_sum
    intro h hh
    have hd := mem_range.mp hh
    split
    next hmem =>
      have k := rare h hd hmem
      have a : n*v h ≤ 2*129^2*p + 16*C*M := by
        have e : n*(2*129^2/M^4 + 16*C*M/n) = 2*129^2*p + 16*C*M := by
          rw [scale]
          field_simp; ring
        rw [←e]
        exact mul_le_mul_of_nonneg_left k np.le
      have w := mul_le_mul_of_nonneg_right (w_bounds hd).2.2
        (mul_nonneg np.le (opt_nn hn hu av hd))
      apply le_trans (b:=L)
      · unfold L
        linarith only [w, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) d),
          mul_le_mul_of_nonneg_left mp' (show (0:ℝ) ≤ C*d by positivity)]
      · exact le_add_of_nonneg_left (by positivity)
    next hmem =>
      rw [add_zero]
      exact ordinary hn hu av cp np hd (mass h hd hmem)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at b
  have sub : ((range d).filter fun h => h ∈ R) ⊆ R := fun _ hi => (mem_filter.mp hi).2
  have cnt : (((range d).filter fun h => h ∈ R).card:ℝ) ≤ R.card := by
    exact_mod_cast card_le_card sub
  have k := mul_le_mul_of_nonneg_right cnt lp
  unfold L at b k
  unfold Dconst
  linarith only [b,k,mul_le_mul_of_nonneg_left small
    (show (0:ℝ) ≤ (4*129^2 + 32*C)*d by positivity)]

#print axioms total_loss
#print axioms numerator
#print axioms ordinary
#print axioms denominator
end Lower

