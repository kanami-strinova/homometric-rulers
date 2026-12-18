import Limit
namespace Sumsets

lemma seedLimit (b : Bool) {N a c : ℕ} (ha : 0 < a) (hn : N ≤ a*a)
    (h : ∀ k : ℕ, ∃ t : ℕ, k ≤ a*t+c ∧ 2 ≤ a*t+c ∧ N*(t*t) ≤ F b (a*t+c)) :
    ratio N a ≤ L b := by
  by_contra! hl
  obtain ⟨K,hK⟩ := cutoff (c+1) (sub_pos.mpr hl)
  obtain ⟨t,ht,ht',hF⟩ := h K
  have w := approx hn ha (by omega : 0 < a*t+c+1) (hK (a*t+c+1) (by omega))
    (t:=t) (by omega) hF
  linarith [anchor b ht']

theorem positive_limit : (41:ℝ)/64 ≤ L true := by
  have r : ratio 41 8 ≤ L true := by
    apply seedLimit (c:=8) _ (by decide) (by decide)
    intro k
    refine ⟨k+2,by omega,by omega,?_⟩
    have h := le_F (positive_bound (8*(k+2)+8) (by omega))
    rwa [show (8*(k+2)+8)/8-1 = k+2 by omega] at h
  norm_num [ratio] at r
  exact r

theorem signed_limit : (7:ℝ)/9 ≤ L false := by
  have r : ratio 7 3 ≤ L false := by
    apply seedLimit (c:=5) _ (by decide) (by decide)
    intro k
    refine ⟨2*(k+1),by omega,by omega,?_⟩
    have h := le_F (signed_bound (3*(2*(k+1))+5) (by omega))
    rwa [show (3*(2*(k+1))+5-5)/6 = k+1 by omega] at h
  norm_num [ratio] at r
  exact r

theorem compare_limits : L true ≤ L false := by
  refine csSup_le (show (scores true).Nonempty from ⟨_,2,le_rfl,rfl⟩) ?_
  rintro _ ⟨n,hn,rfl⟩
  have h : F true n ≤ F false n := by
    obtain ⟨A,B,C,a,b,c,h⟩ := optimal true hn
    exact le_F ⟨A,B,C,⟨by simp [Sign],a.2⟩,⟨by simp [Sign],b.2⟩,⟨by simp [Sign],c.2⟩,h⟩
  apply le_trans _ (anchor false hn)
  unfold ratio
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma truncate {A B : Finset ℤ} {N R : ℕ} (h : Cover A B N) (hr : R ≤ N) : Cover A B R :=
  fun u hu => h u (Finset.mem_range.mpr ((Finset.mem_range.mp hu).trans_le hr))

theorem signed_anchor (n : ℕ) (hn : 2 ≤ n) : ratio (F false n - 1) n ≤ L false := by
  by_cases h0 : F false n = 0
  · have := signed_limit
    simp [h0,ratio]
    linarith
  apply seedLimit (c:=n+2) _ (by omega) ((Nat.sub_le _ _).trans (F_le false n))
  intro k
  let t := 2*(k+1)
  have ht : 0 < t := by omega
  have h' : t ≤ n*t := Nat.le_mul_of_pos_left t (by omega)
  refine ⟨t,by omega,by omega,?_⟩
  let p : ℤ := (↑t : ℤ)*↑(k+1)
  have hp : p+p = (↑(t*t : ℕ) : ℤ) := by unfold p t; push_cast; ring
  obtain ⟨X,Y,Z,⟨_,_,_,cx⟩,⟨_,_,_,cy⟩,⟨_,_,_,cz⟩,xy,xz,yz⟩ := optimal false hn
  exact le_F (liftSigned (N:=F false n - 1) ht p hp (truncate xy (by omega))
    (truncate xz (by omega)) (truncate yz (by omega))
    (by rw [cx,Nat.mul_add]; omega) (by rw [cy]; omega) (by rw [cz]; omega))

def signedScores : Set ℝ := {x | ∃ n : ℕ, 2 ≤ n ∧ ratio (F false n - 1) n = x}

theorem signed_sup : L false = sSup signedScores := by
  have hu : ∀ x ∈ signedScores, x ≤ L false := by
    rintro _ ⟨n,hn,rfl⟩
    exact signed_anchor n hn
  have hs : sSup signedScores ≤ L false :=
    csSup_le (show signedScores.Nonempty from ⟨_,2,le_rfl,rfl⟩) hu
  refine le_antisymm ?_ hs
  by_contra! hl
  let ε := (L false - sSup signedScores)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨K,hK⟩ := convergence false he
  obtain ⟨M,hM⟩ := cutoff 1 he
  let k := K+M+2
  have hk : 2 ≤ k := by omega
  have h₁ := (hK k (by omega)).1
  have h₂ : ratio (F false k - 1) k ≤ sSup signedScores :=
    le_csSup (show BddAbove signedScores from ⟨_,hu⟩) ⟨k,hk,rfl⟩
  have h₃ : (1:ℝ) < ε*(↑k*↑k) := by
    have h₄ := hM k (by omega)
    have h₅ : (2:ℝ) ≤ ↑k := by exact_mod_cast hk
    rw [← mul_assoc]
    norm_num at h₄
    nlinarith
  have h₄ : ratio (F false k) k - ratio (F false k-1) k < ε := by
    unfold ratio
    rw [← sub_div, div_lt_iff₀ (by positivity)]
    have h₅ : (↑(F false k) : ℝ) ≤ ↑(F false k-1) + 1 := by
      exact_mod_cast (show F false k ≤ (F false k-1)+1 by omega)
    linarith
  unfold ε at h₁ h₄
  linarith

#print axioms positive_bound
#print axioms signed_bound
#print axioms positive_limit
#print axioms signed_limit
#print axioms compare_limits
#print axioms convergence
#print axioms signed_sup
end Sumsets
