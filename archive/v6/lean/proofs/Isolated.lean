import LowerModel

open Finset Joint.Runs
noncomputable section
namespace Lower
variable {S : Finset ℤ} {h : ℕ} {δ : ℝ}

def Isolated (S : Finset ℤ) (h : ℕ) : Prop :=
  ∀ p ∈ bin S h, ∀ y ∈ S, |p.1-y| ≠ 1 ∧ |p.2-y| ≠ 1

theorem diagonal (hi : Isolated S h) (hh : 0 < h)
    {p q : Site} (hp : p ∈ bin S h) (hq : q ∈ pairs S) (δ : ℝ) :
    cov δ p q = if q=p then 1 else 0 := by
  obtain ⟨px,py⟩ := hi p hp q.1 (mem_product.mp (mem_filter.mp hq).1).1
  obtain ⟨qx,qy⟩ := hi p hp q.2 (mem_product.mp (mem_filter.mp hq).1).2
  have u := (mem_filter.mp hq).2
  have v := (mem_filter.mp hp).2
  unfold lag at v
  simp only [cov,maCov,if_neg px,if_neg py,if_neg qx,if_neg qy,sub_zero]
  simp only [Prod.ext_iff]
  split_ifs <;> first | norm_num1; done | omega

lemma on_bin (S : Finset ℤ) (h : ℕ) (W : Coeff) :
    ∑ p ∈ pairs S, indicator h p * W p = mean S W h := by
  simp [mean,bin,sum_filter,indicator]

theorem score (hi : Isolated S h) (hh : 0 < h) (W : Coeff) (δ : ℝ) :
    cross S δ (indicator h) W = mean S W h := by
  unfold cross
  simp_rw [mul_assoc,← mul_sum]
  rw [on_bin]
  unfold mean
  apply sum_congr rfl
  intro p hp
  dsimp only
  rw [sum_congr rfl (g:=fun q => W q * (if q=p then 1 else 0))
      (fun q hq => by rw [diagonal hi hh hp hq δ])]
  simp [(mem_filter.mp hp).1]

theorem risk_expand (S : Finset ℤ) (δ : ℝ) (W Z : Coeff) (t : ℝ) :
    risk S δ (fun p => W p - t*Z p) =
      risk S δ W - 2*t*cross S δ Z W + t^2*risk S δ Z := by
  rw [show 2*t*cross S δ Z W = t*cross S δ W Z + t*cross S δ Z W by
        rw [cross_sym S δ W Z];ring]
  unfold risk cross
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

theorem risk_diff (S : Finset ℤ) (hn : 0 ≤ δ) (hu : δ ≤ 1) (W Z : Coeff) :
    risk S δ (fun p => W p - Z p) ≤ 2*(risk S δ W + risk S δ Z) := by
  have a := risk_nonneg S hn hu (fun p => W p - (-1)*Z p)
  rw [risk_expand] at a
  have b := risk_expand S δ W Z 1
  simp only [one_mul] at b
  linarith

def avg (S : Finset ℤ) (h : ℕ) : Coeff := fun p => indicator h p / (bin S h).card

theorem avg_mean (hm : 0 < (bin S h).card) : feasible S h (avg S h) := by
  intro t
  unfold mean avg
  simp_rw [div_eq_mul_inv,← sum_mul]
  have f (p : Site) (hp : p ∈ bin S t) : indicator h p = if t=h then 1 else 0 := by
    simp only [indicator,(mem_filter.mp hp).2]
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul]
  by_cases b : t=h
  · subst t
    simp [mul_inv_cancel₀ (show ((bin S h).card:ℝ) ≠ 0 by positivity)]
  · simp [b]

lemma risk_scale (S : Finset ℤ) (δ : ℝ) (W : Coeff) (m : ℝ) :
    risk S δ (fun p => W p/m) = risk S δ W / m^2 := by
  unfold risk cross
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← inv_pow]; ring

theorem isolated_exact (hi : Isolated S h) (hh : 0 < h) (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hm : 0 < (bin S h).card) :
    Optimal S δ h (1 / (bin S h).card) := by
  have s : risk S δ (indicator h) = ((bin S h).card:ℝ) := by
    rw [risk,score hi hh]
    have f (p : Site) (hp : p ∈ bin S h) : indicator h p = 1 := by
      simp [indicator,(mem_filter.mp hp).2]
    unfold mean
    rw [sum_congr rfl f]
    simp
  have mp : (0:ℝ) < (bin S h).card := by exact_mod_cast hm
  constructor
  · refine ⟨avg S h,avg_mean hm,?_⟩
    unfold avg
    rw [risk_scale,s]
    field_simp; ring
  · intro W hw
    have a := risk_nonneg S hn hu
      (fun p => W p - (1/((bin S h).card:ℝ))*indicator h p)
    rw [risk_expand,s,score hi hh,hw h,if_pos rfl] at a
    have e : (1/((bin S h).card:ℝ))^2 * (bin S h).card = 1/(bin S h).card := by
      field_simp; ring
    rw [e] at a
    linarith

theorem unique {u v : ℝ} (a : Optimal S δ h u) (b : Optimal S δ h v) : u = v := by
  obtain ⟨P,hp,ep⟩ := a.1
  obtain ⟨Q,hq,eq⟩ := b.1
  exact le_antisymm ((a.2 Q hq).trans_eq eq) ((b.2 P hp).trans_eq ep)

#print axioms diagonal
#print axioms score
#print axioms risk_diff
#print axioms isolated_exact
#print axioms unique
end Lower

