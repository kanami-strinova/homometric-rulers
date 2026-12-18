import Blueprint

/-! Instantiation of the integer placement for the two-mask construction.
The two ceilings, the number of end copies, and the common phase all refer
to the same value of N supplied by the simultaneous budget witness. -/

namespace Pack
open PlacementV4

private theorem copies_bound (N b : ℤ) (hN : 0 < N) (hb : 0 < b)
    (hnext : N ≤ b^2) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ ℓ ≤ 30000*b ∧
      20011*N ≤ ℓ*(500*b) ∧ ℓ*(500*b) < 20011*N+500*b := by
  obtain ⟨ℓ,hℓ,hl,hu⟩ := ceilCopies (20011*N) (500*b) (by positivity) (by positivity)
  have hb2 : b ≤ b^2 := by nlinarith
  refine ⟨ℓ,hℓ,?_,hl,hu⟩
  apply le_of_mul_le_mul_right _ (show 0 < 500*b by positivity)
  linarith only [hu,hnext,hb2,sq_nonneg b]

private theorem placement_at {n d N : ℕ} (q : ℤ) (hn : 1 ≤ n)
    (hbig : (10:ℤ)^140 ≤ N) (hq : (N:ℤ) = 2000*q+1)
    (hl : T n*((N:ℤ)^2+16008*N) ≤ E n d)
    (hu : E n d < T n*((N:ℤ)^2+(16008+2*2000+1)*N))
    (hd : (d:ℤ) ≤ 2000000000*n*(N:ℤ)^2) :
    Nonempty (Plan n d) := by
  have hlarge : 100000 ≤ (N:ℤ) := by
    exact le_trans (by norm_num : (100000:ℤ) ≤ 10^140) hbig
  have hN : 0 < (N:ℤ) := by omega
  have hT : 0 < T n := by unfold T; omega
  have hv : 0 ≤ v n := by unfold v; omega
  have htv : v n ≤ 400*T n := by unfold v T; omega
  have hw : 0 ≤ w n := by unfold w; omega
  have htn : (n:ℤ) ≤ T n := by unfold T; omega
  have hs : 100000*T n ≤ T n*N := by
    rw [mul_comm 100000]
    exact mul_le_mul_of_nonneg_left hlarge hT.le
  have hsq : 100000*(T n*N) ≤ T n*(N:ℤ)^2 := by
    have h := mul_le_mul_of_nonneg_right hs hN.le
    linarith only [h]
  have hwid : v n+w n < T n*N := by unfold w; linarith only [htv,hs,hT]
  obtain ⟨z,hz,hprev,hnext⟩ := ceilSqrt 1 N (by decide) (by omega)
  rw [one_mul] at hprev hnext
  let b := z.toNat
  have hbz : (b:ℤ) = z := Int.toNat_of_nonneg hz.le
  rw [← hbz] at hz hprev hnext
  have hcut := sqrtSlack (2*(10^20)^2*2000000000) b N (by norm_num)
    (le_trans (by norm_num) hbig) hprev hnext
  have hbN : b ≤ N := by
    have h := hcut.2
    norm_num at h
    omega
  have hcut' : 2*(10^20)^2*2000000000*b ≤ N := by
    exact_mod_cast hcut.2
  obtain ⟨a,ha,hap,hac⟩ := ceilSqrt 58062863 (4002*75600*N) (by decide) (by omega)
  obtain ⟨ha',hU⟩ := shortOverhang (4002*75600) 58062863 29031431 a b n 75600 N
    (U0 n a) (by decide) (by decide) (by decide) (by omega) (by decide) (by omega)
    hnext hap le_rfl
  let L : ℤ := 2*58062863*(4002*75600)+29031431+1
  have hU' : U0 n a ≤ (4000+2)*T n*N+L*T n*b := by
    unfold T L
    linarith only [hU]
  obtain ⟨hsize,hg,hshift⟩ := phaseSlack (T n) 4000 N 2000 (w n) (v n) 0 500 b 800 L
    (U0 n a) hT (by decide) (by decide) (by unfold L; norm_num)
    (by decide) (by decide) hv le_rfl (by unfold w; linarith only [htv]) hU'
    hprev hnext (le_trans (by unfold L; norm_num) hbig)
  obtain ⟨ℓ,hℓ,hℓ',hcl,hcu⟩ := copies_bound N b hN hz hnext
  have hceil : (16008+2*2000+3)*T n*N ≤ ℓ*g n b := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_left hcl hT.le]
  have hprev' : ℓ*g n b < (16008+2*2000+3)*T n*N + g n b := by
    unfold g
    linarith only [mul_lt_mul_of_pos_left hcu hT]
  obtain ⟨hterm,hcap,_⟩ := margins d (E n d) (v n) (T n) N 4000 16008 2000
    (w n) (g n b) ℓ rfl hT hN (by decide) (by decide) hwid hl hu hceil hprev'
  have hr : 0 < 500*T n := by positivity
  have hrg : 500*T n ≤ g n b := le_mul_of_one_le_right hr.le (by omega)
  obtain ⟨θ,hθ,_,hphase⟩ := mainRightPhase (g n b) (E n d) (500*T n) (v n)
    (U0 n a) (T n) N 4000 2000 (w n) 0 ℓ hT (by decide) (by decide) (by omega)
    hv hw le_rfl hr hrg hsize hg hshift hl hcap
  have hgap : 2*g n b + U0 n a + v n < E n d - ℓ*g n b := by
    change 4*g n b + U0 n a + w n + 0 ≤ (4000+3)*T n*N at hshift
    linarith only [hshift,hcap,hrg,hr,hw,hwid,hsq,hs,hT]
  have he : E n d = (d:ℤ)-1-v n := rfl
  have hlow : T n*(N:ℤ)^2 ≤ d := by linarith only [hl,he,hv,hs,hT]
  have hhalf : (d:ℤ) ≤ 2*h1 n N := by
    unfold h1 w
    linarith only [hu,he,htv,hsq,hs,hT]
  have hroom : h1 n N + 2*n ≤ d := by
    unfold h1 w
    linarith only [hl,he,htn,hv,hs,hT]
  refine ⟨⟨N,b,q,a,ℓ,3*g n b + U0 n a + θ,hn,by omega,hq,by omega,hbN,hcut',
    ha,ha',hac,hℓ,hℓ',hlow,hd,hhalf,hroom,hterm,le_add_of_nonneg_right hθ,hgap,?_⟩⟩
  simpa only [add_zero] using hphase

theorem plan_exists {n d : ℕ} (hn : 1 ≤ n)
    (pl : BudgetMask.Placed 75600 30240000 16008 2000 (10^140) n d) :
    Nonempty (Plan n d) := by
  obtain ⟨N,q,hbig,_,hq,hl,hu,_,hd⟩ := pl (v n) (by unfold v; omega) (by unfold v; omega)
  have hN : 0 ≤ N := le_trans (by norm_num) hbig
  have hd' : (d:ℤ) ≤ 2000000000*n*N^2 := by
    apply le_trans hd
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Int.natCast_nonneg n)) (sq_nonneg N)
  apply placement_at (N := N.toNat) q hn
  all_goals rw [Int.toNat_of_nonneg hN]
  · exact hbig
  · exact hq
  · exact hl
  · exact hu
  · exact hd'

#print axioms plan_exists

end Pack
