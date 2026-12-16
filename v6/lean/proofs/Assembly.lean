import Lift
import Reduction

open Finset DirectPair Digits
noncomputable section
namespace Lower

/-- Raw divisibility data and unshifted cohort membership for one residue.
No assertion of any actual sample in the reflected design is assumed. -/
def RareData (U V : Finset ℤ) (M D : ℕ) (R S : Finset (Filler.Coord D)) (h : ℕ) :=
  ∃ (g : Lift.Grid h) (L P C t i j : ℤ),
    Lift.Groups U V M D (M^4) R S g L P C 12 ∧
    0 ≤ t ∧ t < (M^4:ℕ) ∧ 0 ≤ i ∧ i < 5 ∧ 0 ≤ j ∧ j < 12 ∧
    -g.w ≤ C+rare D (M^4) t 12 i j-(L+P) ∧ C+rare D (M^4) t 12 i j-(L+P) ≤ g.w ∧
    g.T ∣ (h:ℤ)-(C+rare D (M^4) t 12 i j-(L+P))

/-- The remaining template obligations are geometric. The coverage
constants c,k and the overhead H are chosen before the dimension.
Idx and Bad are interval left endpoints for marks and exceptional lags,
respectively. Neither a positive number of clean lags nor the existence
of any statistical estimator is a field of this record. -/
structure Assembly (U V : Finset ℤ) (v : ℤ) (d M D n : ℕ) (R S : Finset (Filler.Coord D))
    (c k H : ℝ) where
  N : ℕ
  b : ℕ
  P : ℕ
  width : ℕ
  A : ℕ
  K : ℕ
  W : ℕ
  C : ℤ
  w : ℤ
  idx : Finset ℤ
  bad : Finset ℤ
  rareSet : Finset ℕ
  direct : PlacementV4.Direct U V
  spanU : Span U ((d:ℤ)-1-v)
  spanV : Span V v
  bsize : b ≤ N
  idx_size : idx.card ≤ 2*N+P*b
  blocks : ∀ x ∈ add U V, ∃ a ∈ idx, a ≤ x ∧ x < a+(width:ℤ)*n
  overhead : (((2+P)*width:ℕ):ℝ)^2 ≤ H
  overhead_ge : 1 ≤ H
  cpos : 0 < c
  kpos : 0 < k
  ksize : 2*(K:ℝ)*A ≤ k
  enough : n*N^2 ≤ d
  lower : 75600*(n:ℤ)*(N:ℤ)^2 ≤ d
  upper : (d:ℤ) ≤ (K:ℤ)*n*(N:ℤ)^2
  c0 : 0 ≤ C
  large : 8*(C+1) ≤ N
  small : w ≤ 75600*(n:ℤ)*N
  start : 0 < C*N*(75600*(n:ℤ))+w
  asize : 8 ≤ A
  bad_size : bad.card ≤ A*N*b
  cut : 2*A^2*W*b ≤ N
  select : ∀ h : ℕ, C*N*(75600*(n:ℤ))+w ≤ h → 2*h ≤ d →
    ∀ l a : ℤ, (h:ℤ) = 75600*(n:ℤ)*l+60*(n:ℤ)*48+a →
    (100*(D:ℤ)) ∣ a → 2*(n:ℤ) ≤ a → a < 3*(n:ℤ) →
    (∀ x ∈ bad, (h:ℤ) < x ∨ x+(W:ℤ)*n ≤ h) →
    ∃ L B : ℤ, DigitLink.Windows (add U V) M (M^4) R S L B 12 h ∧ (h:ℤ) = B+a-L
  rareData : ∀ h ∈ rareSet, M < h ∧ h+M+n ≤ d ∧ (100*D) ∣ h ∧ RareData U V M D R S h
  remaining : ∀ h < d, h ∉ rareSet →
    (↑(min n (d-h)) : ℝ) ≤ c*(bin (add U V) h).card

variable {U V : Finset ℤ} {v : ℤ} {d M D n : ℕ} {R S : Finset (Filler.Coord D)}
variable {c k H Q : ℝ}

lemma Assembly.special_lag (T : Assembly U V v d M D n R S c k H)
    (good : Good M D R S) (size : n=100*D*M^4) (h : ℕ)
    (hs : T.C*T.N*(75600*(n:ℤ))+T.w ≤ h) (hu : 2*h ≤ d)
    (l a : ℤ) (e : (h:ℤ)=75600*(n:ℤ)*l+60*(n:ℤ)*48+a)
    (div : (100*(D:ℤ)) ∣ a) (lo : 2*(n:ℤ) ≤ a) (hi : a < 3*(n:ℤ))
    (out : ∀ x ∈ T.bad, (h:ℤ) < x ∨ x+(T.W:ℤ)*n ≤ h) :
    Isolated (add U V) h ∧ (bin (add U V) h).card = M-2 := by
  obtain ⟨L,B,hw,he⟩ := T.select h hs hu l a e div lo hi out
  obtain ⟨u,rfl⟩ := div
  have hp : 0 < 100*(D:ℤ) := by have := good.eq;omega
  have sz : (n:ℤ) = 100*(D:ℤ)*((M^4:ℕ):ℤ) := by exact_mod_cast size
  let t := u-2*((M^4:ℕ):ℤ)
  have ht : 0 ≤ t := by
    apply nonneg_of_mul_nonneg_left _ hp
    unfold t
    linarith
  have ht' : t < (M^4:ℕ) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold t
    linarith
  refine DigitLink.windows_count good hw ht ht' (i:=0) (j:=2)
    (by decide) (by decide) (by decide) (by decide) ?_
  unfold rare Digits.n Digits.p t
  linarith

theorem Assembly.selected (T : Assembly U V v d M D n R S c k H)
    (good : Good M D R S) (size : n=100*D*M^4) :
    ∃ J : Finset ℕ, (d:ℝ) ≤ k*(100*D:ℕ)*J.card ∧
      ∀ h ∈ J, 0 < h ∧ 2*h ≤ d ∧ Isolated (add U V) h ∧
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
    obtain ⟨_,hs,hu,⟨l,a,e,hp',lo,hi⟩,out⟩ := b h hh
    have hd : (100*(D:ℤ)) ∣ a := by simpa using hp'
    refine ⟨by omega,by omega,T.special_lag good size _ (by omega) (by omega) l a
      (by omega) hd lo hi ?_⟩
    simpa only [Int.toNat_of_nonneg hp.le] using out

theorem Assembly.layout (T : Assembly U V v d M D n R S c k H)
    (good : Good M D R S) (size : n=100*D*M^4) (fit : H*n ≤ Q) (qd : Q ≤ d) :
    ∃ J R' : Finset ℕ, Layout (add U V) (add U (rev V v)) d M (100*D) n Q c k J R' := by
  have dp : 0 < D := by have := good.eq; omega
  have mp : 0 < M := by have := good.big; omega
  have np : 0 < n := by rw [size];positivity
  have nd : n ≤ d := by
    have e := mul_le_mul_of_nonneg_right T.overhead_ge (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (n:ℝ) ≤ d by linarith)
  have rr (h : ℕ) (hr : h ∈ T.rareSet) : 0 < (bin (add U V) h).card ∧
      ∃ x : ℤ, ∀ i ∈ Filters.win ((M:ℤ)/4), x+i ∈ add U (rev V v) ∧
        x+(h:ℤ)+i ∈ add U (rev V v) := by
    obtain ⟨g,L,P,C,t,i,j,gr,lt,ut,li,ui,lj,uj,lo,up,co⟩ := (T.rareData h hr).2.2.2
    exact Lift.paired_runs good gr lt ut li ui lj uj v lo up co
  have full : Complete (add U V) d := by
    intro h hh
    rw [← bin_card]
    by_cases he : h ∈ T.rareSet
    · exact (rr h he).1
    · have x := T.remaining h hh he
      by_contra bad
      rw [show (bin (add U V) h).card = 0 by omega,Nat.cast_zero,mul_zero] at x
      have m : 0 < min n (d-h) := by omega
      exact (not_lt.mpr x) (by exact_mod_cast m)
  have valid := valid_of_cover T.direct T.spanU T.spanV full T.bsize T.idx_size
    T.blocks T.enough T.overhead fit
  obtain ⟨J,jm,js⟩ := T.selected good size
  refine ⟨J,T.rareSet,valid,by omega,nd,good.big,by have := good.eq;omega,
    size,T.cpos,T.kpos,jm,js,T.remaining,?_⟩
  intro h hh
  obtain ⟨a,b,c,_⟩ := T.rareData h hh
  exact ⟨a,b,c,(rr h hh).2⟩

#print axioms Assembly.special_lag
#print axioms Assembly.selected
#print axioms Assembly.layout
end Lower

