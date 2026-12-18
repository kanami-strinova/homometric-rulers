import Minimizer
import DirectPair

/-!
The information inverse yields the attained per-lag minima.
The index set includes the variance coordinate. All products are
unordered and the normal equations include diagonal products.
-/
open Finset
noncomputable section
namespace Lower.Fisher

def Scores (S : Finset ℤ) (δ : ℝ) (d : ℕ) (P : ℕ → Coeff) : Prop :=
  ∀ j < d, ∀ p ∈ pairs S, ∑ q ∈ pairs S, cov δ p q * P j q = indicator j p

def info (S : Finset ℤ) (P : ℕ → Coeff) (i j : ℕ) := mean S (P j) i

def Inverse (S : Finset ℤ) (P : ℕ → Coeff) (d : ℕ) (Z : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < d, ∀ j < d, (∑ k ∈ range d, info S P i k * Z k j) = if i=j then 1 else 0

def trial (P : ℕ → Coeff) (Z : ℕ → ℕ → ℝ) (d h : ℕ) : Coeff :=
  fun p => ∑ k ∈ range d, P k p * Z k h

variable {S : Finset ℤ} {δ v : ℝ} {d : ℕ} {P : ℕ → Coeff} {Z : ℕ → ℕ → ℝ}

theorem trial_feasible (hs : ∀ x ∈ S, 0 ≤ x ∧ x < d)
    (inv : Inverse S P d Z) {h : ℕ} (hh : h < d) :
    feasible S h (trial P Z d h) := by
  intro i
  by_cases hi : i < d
  · rw [← inv i hi h hh]
    unfold mean trial info
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => (sum_mul _ _ _).symm)
  · have e : bin S i = ∅ := by
      ext ⟨x,y⟩
      simp only [Finset.not_mem_empty,iff_false]
      intro hp
      simp only [bin,pairs,mem_filter,mem_product,lag] at hp
      have := hs x hp.1.1.1
      have := hs y hp.1.1.2
      omega
    simp [mean,e,show i ≠ h by omega]

theorem cross_score (score : Scores S δ d P) {k : ℕ} (hk : k < d) (W : Coeff) :
    cross S δ W (P k) = mean S W k := by
  rw [← on_bin]
  unfold cross
  apply sum_congr rfl
  intro p hp
  rw [← score k hk p hp, sum_mul]
  apply sum_congr rfl
  intro q _
  ring

theorem cross_trial (score : Scores S δ d P) {h : ℕ} (hh : h < d)
    (Z : ℕ → ℕ → ℝ) {W : Coeff} (hw : feasible S h W) :
    cross S δ W (trial P Z d h) = Z h h := by
  have a : cross S δ W (trial P Z d h) =
      ∑ k ∈ range d, cross S δ W (P k) * Z k h := by
    unfold cross trial
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s:=range d)]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro q _
    ring
  rw [a,sum_congr rfl (g:=fun k => (if k=h then 1 else 0)*Z k h)
      (fun k hk => by rw [cross_score score (mem_range.mp hk),hw k])]
  simp [ite_mul,hh]

theorem optimal (hn : 0 ≤ δ) (hu : δ ≤ 1) (hs : ∀ x ∈ S, 0 ≤ x ∧ x < d)
    (score : Scores S δ d P) (inv : Inverse S P d Z) {h : ℕ} (hh : h < d) :
    Optimal S δ h (Z h h) := by
  have fw := trial_feasible hs inv hh
  have e : risk S δ (trial P Z d h) = Z h h := cross_trial score hh Z fw
  refine ⟨⟨_,fw,e⟩,?_⟩
  intro W hw
  have p := risk_nonneg S hn hu (fun i => W i-1*trial P Z d h i)
  rw [risk_expand,cross_sym,cross_trial score hh Z hw,e] at p
  linarith

theorem diagonal_eq (hn : 0 ≤ δ) (hu : δ ≤ 1) (hs : ∀ x ∈ S, 0 ≤ x ∧ x < d)
    (score : Scores S δ d P) (inv : Inverse S P d Z) {h : ℕ} (hh : h < d)
    (opt : Optimal S δ h v) : v = Z h h :=
  Lower.unique opt (optimal hn hu hs score inv hh)

theorem diagonal_positive (hn : 0 ≤ δ) (hu : δ ≤ 1) (hs : ∀ x ∈ S, 0 ≤ x ∧ x < d)
    (score : Scores S δ d P) (inv : Inverse S P d Z) {h : ℕ} (hh : h < d) :
    0 < Z h h := optimal_pos hn hu (optimal hn hu hs score inv hh)

#print axioms trial_feasible
#print axioms cross_score
#print axioms cross_trial
#print axioms optimal
#print axioms diagonal_eq
#print axioms diagonal_positive

/-- Invertibility on the full parameter list, including lag zero. -/
theorem injective_info (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hs : ∀ x ∈ S, 0 ≤ x ∧ x < d) (ok : DirectPair.Complete S d)
    (score : Scores S δ d P) (f : ℕ → ℝ)
    (ker : ∀ i ∈ range d, ∑ j ∈ range d, info S P i j * f j = 0) :
    ∀ i ∈ range d, f i = 0 := by
  let W : Coeff := fun p => ∑ j ∈ range d, P j p * f j
  have mean_zero (i : ℕ) (hi : i ∈ range d) : mean S W i = 0 := by
    rw [← ker i hi]
    unfold mean W info
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => (sum_mul _ _ _).symm)
  have row (p : Site) (hp : p ∈ pairs S) :
      ∑ q ∈ pairs S, cov δ p q * W q = f (lag p) := by
    have m : lag p ∈ range d := by
      obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hp).1
      have := hs _ u
      have := hs _ v
      rw [mem_range]
      unfold lag
      omega
    unfold W
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul]
    rw [sum_congr rfl (g:=fun j => indicator j p * f j)
        (fun j hj => by rw [score j (mem_range.mp hj) p hp])]
    simp [indicator,ite_mul,m,mem_range.mp m]
  have null : risk S δ W = 0 := by
    have e : risk S δ W = ∑ j ∈ range d, cross S δ W (P j) * f j := by
      unfold risk
      conv_lhs => arg 4; unfold W
      unfold cross
      simp only [sum_mul,mul_sum]
      rw [sum_comm (s:=range d)]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro q _
      ring
    rw [e]
    apply sum_eq_zero
    intro k hk
    rw [cross_score score (mem_range.mp hk),mean_zero k hk,zero_mul]
  have wz (p : Site) (hp : p ∈ pairs S) : W p = 0 := by
    by_contra ne
    exact (risk_strict hn hu ⟨p,hp,ne⟩).ne' null
  intro i hi
  have b : 0 < (bin S i).card := by
    rw [bin_card]
    exact ok i (mem_range.mp hi)
  obtain ⟨p,hp⟩ := card_pos.mp b
  obtain ⟨q,l⟩ := mem_filter.mp hp
  rw [← l,← row p q]
  exact sum_eq_zero fun j hj => by rw [wz j hj,mul_zero]

#print axioms injective_info
end Lower.Fisher
