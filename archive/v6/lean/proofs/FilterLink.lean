import Filters

open Finset Joint.Runs Lower
noncomputable section
namespace Filters

variable {w x : ℤ} {h : ℕ} {S : Finset ℤ}

theorem boundary (hw : 1 ≤ w) (hh : 2*w ≤ (h:ℤ))
    (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S) :
    risk S 0 (prod w x h) = 9/(2*(w:ℝ)^2+1)^2 := by
  rw [product_risk hw hh fit]
  have t : (w:ℝ)/B w = 3/(2*(w:ℝ)^2+1) := by
    rw [div_eq_div_iff (posB hw).ne' (by positivity),B_exact hw,mul_comm]
  rw [sub_zero,one_mul,zero_mul,add_zero,t,div_pow]
  norm_num

/-- Alternating the signs of the observed variables flips the sign of
    the first off-diagonal. The factor at h preserves the target lag. -/
def alt (t : ℤ) : ℝ := if t%2=0 then 1 else -1

lemma alt_mul (x y : ℤ) : alt (y-x) = alt x * alt y := by
  unfold alt
  split_ifs <;> first | omega | norm_num

lemma switch_cov (δ : ℝ) (x y : ℤ) :
    maCov (2-δ) x y = alt x * alt y * maCov δ x y := by
  rw [←alt_mul]
  unfold maCov alt
  simp only [abs_eq_max_neg]
  split_ifs <;> first | omega | ring1

lemma switch_kernel (δ : ℝ) (p q : Site) :
    cov (2-δ) p q = alt (p.2-p.1)*alt (q.2-q.1)*cov δ p q := by
  simp only [cov,switch_cov,alt_mul]
  ring

def switched (h : ℕ) (W : Coeff) (p : Site) :=
  alt h * alt (p.2-p.1)*W p

lemma switch_feasible {W : Coeff} (hW : feasible S h W) : feasible S h (switched h W) := by
  intro t
  have m : mean S (switched h W) t = alt h * alt t * mean S W t := by
    unfold mean switched
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have u := (mem_filter.mp hp).2
    have f := (mem_filter.mp (mem_filter.mp hp).1).2
    unfold Lower.lag at u
    rw [show p.2-p.1=(t:ℤ) by omega]
  rw [m,hW]
  by_cases a : t=h
  · subst t
    simp [alt]
    split_ifs <;> norm_num
  · simp [a]

lemma switch_risk (S : Finset ℤ) (δ : ℝ) (h : ℕ) (W : Coeff) :
    risk S (2-δ) (switched h W) = risk S δ W := by
  unfold risk cross switched
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [switch_kernel]
  unfold alt
  split_ifs <;> ring

lemma transfer_sign {δ v : ℝ} (hV : Optimal S δ h v) : Optimal S (2-δ) h v := by
  obtain ⟨⟨W,a,b⟩,best⟩ := hV
  refine ⟨⟨switched h W,switch_feasible a,(switch_risk S δ h W).trans b⟩,?_⟩
  intro Z z
  have t := switch_risk S (2-δ) h Z
  rw [show (2:ℝ)-(2-δ)=δ by ring] at t
  exact (best _ (switch_feasible z)).trans t.le

theorem sign_iff (S : Finset ℤ) (δ : ℝ) (h : ℕ) (v : ℝ) :
    Optimal S (2-δ) h v ↔ Optimal S δ h v := by
  refine ⟨?_,transfer_sign⟩
  intro a
  have t := transfer_sign a
  rwa [show (2:ℝ)-(2-δ)=δ by ring] at t

#print axioms boundary
#print axioms sign_iff


lemma offset_ok {M p h : ℕ} {s : ℤ}
    (hm : 10 ≤ M) (hp : M ≤ p) (hh : M < h) (hd : p ∣ h)
    (hs : s ∈ sides ((M:ℤ)/4)) :
    ¬p ∣ ((h:ℤ)+s).toNat ∧ (h:ℤ)-M < ((h:ℤ)+s).toNat ∧
      (((h:ℤ)+s).toNat:ℤ) < (h:ℤ)+M := by
  simp only [sides,mem_erase,offsets,win,Rectangle.mem_seg] at hs
  refine ⟨?_,by omega,by omega⟩
  intro b
  by_cases q : 0 < s
  · have z : p ≤ ((h:ℤ)+s).toNat-h := Nat.le_of_dvd (by omega) (Nat.dvd_sub b hd)
    omega
  have z : p ≤ h-((h:ℤ)+s).toNat := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd b)
  omega

theorem rare_bound' {δ v C n : ℝ} {M p h d : ℕ}
    (opt : Lower.Optimal S δ h v) (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hm : 10 ≤ M) (hp : M ≤ p) (hh : M < h) (ht : h+M < d) (div : p ∣ h)
    (hd : δ*(M:ℝ)^2 ≤ 1) (pos : 0 < n) (hc : 0 < C)
    (fit : ∀ i ∈ win ((M:ℤ)/4), x+i ∈ S ∧ x+(h:ℤ)+i ∈ S)
    (mult : ∀ k < d, ¬p ∣ k → (h:ℤ)-M < k → (k:ℤ) < (h:ℤ)+M →
      n ≤ C*((Lower.bin S k).card:ℝ)) :
    v ≤ 2*129^2/(M:ℝ)^4 + 16*C*(M:ℝ)/n := by
  have t : δ*((M:ℤ):ℝ)^2 ≤ 1 := by simpa using hd
  have z : ∀ s ∈ sides ((M:ℤ)/4), n ≤ C*((bin S ((h:ℤ)+s).toNat).card:ℝ) := by
    intro s hs
    obtain ⟨a,b,c⟩ := offset_ok hm hp hh div hs
    exact mult _ (by omega) a b c
  simpa using rare_bound (M:=(M:ℤ)) (w:=((M:ℤ)/4)) opt hn hu
    (by omega) (by omega) (by omega) (by omega) t pos hc fit z

#print axioms offset_ok
#print axioms rare_bound'
end Filters
