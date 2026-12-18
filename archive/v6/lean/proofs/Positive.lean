import LowerModel

/-!
Strict positivity even at the spectral zero. Choose a nonzero
coefficient with least sum of its two positions. Its own two
difference channels cannot see any other nonzero coefficient.
-/
open Finset
noncomputable section
namespace Lower

lemma diff_support {x i : ℤ} (h : x < i) : feat (x,false) i = 0 := by
  simp [feat,show x ≠ i by omega, show x ≠ i+1 by omega]

lemma diff_diagonal (p : Site) (hp : p.1 ≤ p.2) :
    tensor feat (p.1,false) (p.2,false) p ≠ 0 := by
  by_cases h : p.1 = p.2
  · simp [tensor,feat,h]
    norm_num
  · unfold tensor
    rw [diff_support (show p.1 < p.2 by omega)]
    simp [feat]

lemma diff_other (p q : Site) (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2)
    (hs : p.1+p.2 ≤ q.1+q.2) (hd : q ≠ p) :
    tensor feat (p.1,false) (p.2,false) q = 0 := by
  have neq : ¬ (q.1=p.1 ∧ q.2=p.2) := fun e => hd (Prod.ext e.1 e.2)
  have z₁ : feat (p.1,false) q.1 * feat (p.2,false) q.2 = 0 := by
    by_cases a : p.1 < q.1
    · rw [diff_support a,zero_mul]
    · rw [diff_support (show p.2 < q.2 by omega),mul_zero]
  have z₂ : feat (p.1,false) q.2 * feat (p.2,false) q.1 = 0 := by
    rw [diff_support (show p.1 < q.2 by omega),zero_mul]
  unfold tensor
  rw [z₁,z₂,zero_add]

theorem risk_energy (S : Finset ℤ) (δ : ℝ) (W : Coeff) :
    2*risk S δ W = ∑ a ∈ channels S, ∑ b ∈ channels S, weight δ a * weight δ b *
      (∑ p ∈ pairs S, W p * tensor feat a b p)^2 := by
  unfold risk cross
  simp only [sq,sum_mul,mul_sum]
  conv_rhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm (s:=channels S)]
  apply sum_congr rfl
  intro p hp
  conv_rhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm (s:=channels S)]
  apply sum_congr rfl
  intro q hq
  rw [← mul_assoc,mul_comm (2:ℝ),mul_assoc,← gram_cov δ hp hq]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem risk_strict {S : Finset ℤ} {δ : ℝ} {W : Coeff}
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (hw : ∃ p ∈ pairs S, W p ≠ 0) :
    0 < risk S δ W := by
  let A := (pairs S).filter fun p => W p ≠ 0
  have he : A.Nonempty := by
    obtain ⟨x,hx,h⟩ := hw
    exact ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨p,hp,hmin⟩ := A.exists_min_image (fun q => q.1+q.2) he
  obtain ⟨hp',hpw⟩ := mem_filter.mp hp
  have ord := (mem_filter.mp hp').2
  have ch (x : ℤ) (hx : x ∈ S) : (x,false) ∈ channels S :=
    mem_product.mpr ⟨mem_union_left _ hx,by simp⟩
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp').1
  have ne : (∑ q ∈ pairs S, W q * tensor feat (p.1,false) (p.2,false) q) ≠ 0 := by
    rw [sum_eq_single_of_mem p hp']
    · exact mul_ne_zero hpw (diff_diagonal p ord)
    · intro q hq hne
      by_cases w : W q = 0
      · rw [w,zero_mul]
      · have s := hmin q (mem_filter.mpr ⟨hq,w⟩)
        rw [diff_other p q ord (mem_filter.mp hq).2 s hne,mul_zero]
  have nn (a : ℤ × Bool) : 0 ≤ weight δ a := by unfold weight; split <;> linarith
  have pos (x : ℤ) : 0 < weight δ (x,false) := by simp [weight]; linarith
  let E := fun a b => weight δ a * weight δ b *
      (∑ q ∈ pairs S, W q * tensor feat a b q)^2
  have non (a b : ℤ × Bool) : 0 ≤ E a b :=
    mul_nonneg (mul_nonneg (nn a) (nn b)) (sq_nonneg _)
  have t : 0 < E (p.1,false) (p.2,false) :=
    mul_pos (mul_pos (pos _) (pos _)) (sq_pos_of_ne_zero ne)
  have b : E (p.1,false) (p.2,false) ≤ ∑ j ∈ channels S, E (p.1,false) j :=
    single_le_sum (fun j _ => non _ j) (ch _ hy)
  have a : (∑ j ∈ channels S, E (p.1,false) j) ≤
      ∑ i ∈ channels S, ∑ j ∈ channels S, E i j :=
    single_le_sum (fun i _ => sum_nonneg fun j _ => non i j) (ch _ hx)
  have r : 0 < 2*risk S δ W := by
    rw [risk_energy]
    exact t.trans_le (b.trans a)
  linarith

theorem optimal_pos {S : Finset ℤ} {δ v : ℝ} {h : ℕ} (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (opt : Optimal S δ h v) : 0 < v := by
  obtain ⟨W,hw,rfl⟩ := opt.1
  apply risk_strict hn hu
  by_contra bad
  have z : mean S W h = 0 := by
    apply sum_eq_zero
    intro p hp
    by_contra ne
    exact bad ⟨p,(mem_filter.mp hp).1,ne⟩
  have := hw h
  rw [if_pos rfl,z] at this
  norm_num at this

#print axioms diff_diagonal
#print axioms diff_other
#print axioms risk_energy
#print axioms risk_strict
#print axioms optimal_pos
end Lower
