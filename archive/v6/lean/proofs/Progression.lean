import EndToEnd

open Finset DirectPair Digits
noncomputable section
namespace Lower
variable {U V : Finset ℤ} {v : ℤ} {d M D n : ℕ} {R S : Finset (Filler.Coord D)}
variable {c k H Q : ℝ}

/-- Preserve the divisibility already present before converting the lags to naturals. -/
theorem Assembly.progression (T : Assembly U V v d M D n R S c k H)
    (good : Good M D R S) (size : n=100*D*M^4) :
    ∃ J : Finset ℕ, (d:ℝ) ≤ k*(100*D:ℕ)*J.card ∧
      ∀ h ∈ J, (100*D) ∣ h ∧ 0 < h ∧ 2*h ≤ d ∧ Isolated (add U V) h ∧
        (bin (add U V) h).card = M-2 := by
  have dp : 0 < D := by have := good.eq; omega
  have mp : 0 < M := by have := good.big; omega
  have np : 0 < n := by rw [size];positivity
  obtain ⟨J,a,b⟩ := PlacementV4.cleanSelected T.bad n (100*D) (M^4) T.N T.A T.W T.b T.K
    12 T.C T.w d (60*(n:ℤ)) (75600*(n:ℤ))
    (by omega) size np (by decide) (by ring) (by ring) T.c0 T.large T.small T.lower
    T.upper T.asize T.bad_size T.cut
  have pos (h : ℤ) (hh : h ∈ J) : 0 < h := T.start.trans_le (b h hh).2.1
  refine ⟨J.image Int.toNat,?_,?_⟩
  · have cj : (J.image Int.toNat).card = J.card := by
      apply card_image_of_injOn
      intro x hx y hy eq
      have := pos x hx
      have := pos y hy
      omega
    rw [cj]
    have a' : (d:ℝ) ≤ 2*(T.K:ℝ)*T.A*(100*D:ℕ)*J.card := by exact_mod_cast a
    exact a'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right T.ksize
      (by positivity)) (by positivity))
  · intro j hj
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hj
    have hp := pos h hh
    obtain ⟨mul,hs,hu,⟨l,a,e,hp',lo,hi⟩,out⟩ := b h hh
    have hd : (100*(D:ℤ)) ∣ a := by simpa using hp'
    have md : (100*D) ∣ h.toNat := by
      have m' : ((100*D:ℕ):ℤ) ∣ (h.toNat:ℤ) := by rw [Int.toNat_of_nonneg hp.le];exact mul
      exact_mod_cast m'
    refine ⟨md,by omega,by omega,T.special_lag good size _ (by omega) (by omega) l a
      (by omega) hd lo hi ?_⟩
    simpa only [Int.toNat_of_nonneg hp.le] using out


theorem isolated_information {A : Finset ℤ} {h : ℕ} {δ : ℝ} {K : ℤ → ℤ → ℝ}
    (inv : Gaussian.Inv A δ K) (iso : Isolated A h) (pos : 0 < h) :
    Gaussian.trace A K h h = ((bin A h).card:ℝ) := by
  rw [← Gaussian.trace_eq inv,mean]
  have unit (p : Site) (hp : p ∈ bin A h) : Gaussian.score A K h p = 1 := by
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have e := Gaussian.score_eq inv h p a
    rw [indicator,if_pos b] at e
    rw [← e]
    symm
    rw [sum_eq_single_of_mem p a]
    · rw [diagonal iso pos hp a, if_pos rfl, one_mul]
    · intro q hq neq
      rw [diagonal iso pos hp hq, if_neg neq, zero_mul]
  rw [sum_congr rfl unit]
  simp

/-- Geometric input for a single prior on all multiples of a common period.
No probabilistic minimax bound is postulated or concluded here. -/
theorem arithmetic_design :
    ∃ c X₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < X₀ ∧
    ∀ (d : ℕ) (X δ Q : ℝ), 0 ≤ δ → δ ≤ 1 → δ*X^2 ≤ 1 → X₀ ≤ X →
      X^5 ≤ Q → Q ≤ d →
    ∃ (M p : ℕ) (A B : Finset ℤ) (J : Finset ℕ) (u : ℕ → ℝ),
      10 ≤ M ∧ p=100*(6*M+6) ∧ (M:ℝ) ≤ c*X ∧ c*X < (M:ℝ)+10 ∧
      p*M^4 ≤ d ∧ Valid A B d Q ∧ (d:ℝ) ≤ Pack.costK*p*J.card ∧
      (∀ h ∈ J, p ∣ h ∧ 0 < h ∧ 2*h ≤ d ∧ Isolated A h ∧ (bin A h).card=M-2 ∧
        ∀ (e : ℝ) (K : ℤ → ℤ → ℝ), Gaussian.Inv A e K →
          Gaussian.trace A K h h = ((M-2:ℕ):ℝ)) ∧
      Information B d δ u ∧ Information B d (2-δ) u ∧
      ((p*M^4:ℕ):ℝ)*total d u ≤ Dconst Pack.costC*d^2 := by
  obtain ⟨C,r,X₀,_,ch,rp,ru,_,xp,sel⟩ :=
    BudgetMask.uniform_choice 75600 30240000 16008 2000 (10^140)
      (by decide) (by decide) (by decide) (by decide) Pack.Hbudget
  refine ⟨r,X₀,rp,ru,xp,?_⟩
  intro d X δ Q hn hu hx hX hQ hd
  obtain ⟨M,n,ten,big,m1,m2,fit,size,cap,_,_,pl,_,mask,R,S,aux,co⟩ :=
    sel d X δ Q hn hx hX hQ hd
  have b := (mul_le_mul_of_nonneg_right ch (Nat.cast_nonneg (α:=ℝ) n)).trans cap
  obtain ⟨U,V,v,⟨T⟩⟩ := Pack.build d M n ten big big size (b.trans hd) pl mask R S aux co
  have good := DigitLink.good_colours big ten rfl co
  let t := T.toAssembly good size aux co
  obtain ⟨J,jm,js⟩ := t.progression good size
  obtain ⟨J',R',L⟩ := t.layout good size b hd
  obtain ⟨u,av,_,_⟩ := attained hn hu L.dim L.valid.completeB
  have info := information hn hu L.valid.endB L.valid.completeB av
  refine ⟨M,100*(6*M+6),add U V,add U (rev V v),J,u,big,rfl,m1,m2,size ▸ L.fit,
    L.valid,jm,?_,info,information_sign info,?_⟩
  · intro h hh
    obtain ⟨m,l,g,i,a⟩ := js h hh
    exact ⟨m,l,g,i,a,fun _ _ inv => by rw [isolated_information inv i l,a]⟩
  · rw [← size]
    exact L.upper hn hu fit av

#print axioms Assembly.progression
#print axioms isolated_information
#print axioms arithmetic_design
end Lower
