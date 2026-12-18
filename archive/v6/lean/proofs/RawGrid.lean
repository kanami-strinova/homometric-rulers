import Combine
import Bad
open Finset DirectPair Digits Lower
noncomputable section
namespace Pack
variable {n d D M : ℕ} {R S : Finset (Filler.Coord D)} {V X Y A : Finset ℤ}
  {mask : Finset ℕ} {p : Plan n d}

lemma raw (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A)
    (size : Digits.n D (M^4)=(n:ℤ)) {h : ℕ} (hl : h0 n p.N ≤ h) (hu : (h:ℤ) ≤ h1 n p.N)
    {l a : ℤ} (e : (h:ℤ)=75600*(n:ℤ)*l+60*(n:ℤ)*48+a)
    (both : ∀ q ∈ bin (add (allU p X Y A) V) h, Hit p X Y V false q.1 ∧ Hit p X Y V true q.2) :
    Clean.Raw (allU p X Y A) V M D R S h a := by
  unfold Clean.Raw
  rw [size]
  refine ⟨grid p h hl hu,rfl,?_,⟨l,e⟩,?_,?_,?_,?_⟩
  · change _ ≤ w n; unfold w T; omega
  · exact groups ti size hl hu (show (2:ℤ) ∈ High.label by decide)
      (show (17:ℤ) ∈ High.label by decide) (show (0:ℤ) ≤ 57 by decide) (by decide)
  · intro i il iu x hx xl xu
    exact pure_left ti ap il iu hx xl xu
  · intro i il iu x hx xl xu
    exact pure_right ti ap il iu hx xl xu
  · intro q hq
    obtain ⟨⟨i,il,iu,ih⟩,⟨j,jl,ju,jh⟩⟩ := both q hq
    obtain ⟨y,b,P,r,f,hy,hb,g1,xe⟩ := ti.xpart _ ih
    obtain ⟨s,k,C,t,u,hs,kl,ku,g2,ye⟩ := ti.ypart _ jh
    unfold Clean.Candidate
    rw [size]
    refine ⟨i,j,y,b,s,k,P,r,f,C,t,u,il,iu,jl,ju,hy,hb,hs,kl,ku,g1,g2,?_,?_⟩
    · change q.1=atPos p false i+60*(n:ℤ)*(y+P)+(n:ℤ)*r+b+f
      omega
    · change q.2=atPos p true j+60*(n:ℤ)*C+(n:ℤ)*(12*k+t)+s+u
      omega

def Hbudget : ℝ := 10^40
def costC : ℝ := 1+(Margins.cost:ℝ)+((4*Mask.cost 20 2 2:ℕ):ℝ)
def costK : ℝ := 10^35

lemma enoughN (p : Plan n d) : n*p.N^2 ≤ d := by
  have h := p.lower
  unfold T at h
  have a : (n:ℤ)*(p.N:ℤ)^2 ≤ d := by
    rw [mul_assoc] at h
    have : 0 ≤ (n:ℤ)*(p.N:ℤ)^2 := by positivity
    omega
  exact_mod_cast a

lemma make (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A)
    (size : Digits.n D (M^4)=(n:ℤ)) (mn : M ≤ n) :
    Nonempty (Sectors (allU p X Y A) V (v n) d M D n R S mask costC costK Hbudget) := by
  obtain ⟨idx,bad,idx_size,blocks,bad_size,pairs⟩ := cover_bad ti ap
  let rare := (range d).filter fun h : ℕ => h0 n p.N ≤ h ∧ (h:ℤ) ≤ h1 n p.N ∧ (100*D) ∣ h
  have pl : (100000:ℤ) ≤ p.N := by exact_mod_cast p.large
  have t := tp p
  have wp : 0 < w n := by unfold w; omega
  have st : (n:ℤ) < h0 n p.N := by
    have hp : 0 ≤ 4000*(p.N:ℤ)*T n := by positivity
    unfold h0
    unfold w T at *
    omega
  refine ⟨{
    N := p.N
    b := p.b
    P := 1000000000
    width := 1000000000
    A := 10^20
    K := 2000000000
    W := 2000000000
    C := 4000
    w := w n
    idx := idx
    bad := bad
    rareSet := rare
    direct := direct ti ap
    spanU := span ti ap
    spanV := ti.spanV
    bsize := p.bsize
    idx_size := idx_size
    blocks := blocks
    overhead := by norm_num [Hbudget]
    overhead_ge := by norm_num [Hbudget]
    cpos := by unfold costC; positivity
    kpos := by unfold costK; positivity
    ksize := by norm_num [costK]
    enough := enoughN p
    lower := p.lower
    upper := p.upper
    c0 := by decide
    large := by omega
    small := by
      change w n ≤ T n*p.N
      unfold w
      rw [mul_comm 400]
      exact mul_le_mul_of_nonneg_left (by omega) t.le
    start := (Int.natCast_nonneg n).trans_lt st
    asize := by decide
    bad_size := bad_size
    cut := p.cut
    select := ?_
    rareMain := ?_
    rest := ?_
    edgeC := by unfold costC; linarith [Nat.cast_nonneg (α:=ℝ) (4*Mask.cost 20 2 2)]
    mainC := by unfold costC; linarith [Nat.cast_nonneg (α:=ℝ) Margins.cost] }⟩
  · intro h l u i a e _ _ _ out
    have hhalf := p.half
    exact raw ti ap size l (by omega) e (pairs h out)
  · intro h hh
    obtain ⟨_,l,u,dd⟩ := mem_filter.mp hh
    have r := p.room
    exact ⟨by omega,by omega,dd,main ti size l u⟩
  · intro h hh hnr
    by_cases hh' : h0 n p.N ≤ h ∧ (h:ℤ) ≤ h1 n p.N
    · exact Or.inl ⟨fun a => hnr (mem_filter.mpr ⟨mem_range.mpr hh,hh'.1,hh'.2,a⟩),
        main ti size hh'.1 hh'.2⟩
    exact Or.inr (ap.edge _ inside h hh (by omega))

#print axioms raw
#print axioms make
end Pack
