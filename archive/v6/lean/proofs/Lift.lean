import DigitLink
import DirectPair

open Finset DirectPair Digits
noncomputable section
namespace Lift

/-- Residue lifting uses the inverse -q of t modulo N when N=t*q+1. -/
theorem progression {N q t C l : ℤ} (ht : 1 ≤ t) (hp : 0 < N) (he : N=t*q+1)
    (hl : C*N ≤ l) (hu : l ≤ N^2+(C-t-1)*N) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < N ∧ 0 ≤ j ∧ j < N ∧ l = C*N+N*j-t*i ∧
      ∀ a b : ℤ, 0 ≤ a → a < N → l = C*N+N*b-t*a → a=i ∧ b=j := by
  let i := q*l % N
  have il : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have iu : i < N := Int.emod_lt_of_pos _ hp
  let j := l-t*(q*l/N)-C
  have eq : l = C*N+N*j-t*i := by
    unfold i j
    rw [Int.emod_def]
    linarith only [congrArg (fun a : ℤ => a*l) he]
  have jl : 0 ≤ j := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith [mul_nonneg (show 0 ≤ t by omega) il]
  have ju : j < N := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_le_mul_of_nonneg_left iu.le (show 0 ≤ t by omega)]
  refine ⟨i,j,il,iu,jl,ju,eq,?_⟩
  intro a b al au ae
  have dz : a-i=N*(a-i-q*(b-j)) := by
    have r : t*(a-i)=N*(b-j) := by linarith
    linarith only [congrArg (fun x : ℤ => x*(a-i)) he,congrArg (fun x : ℤ => q*x) r]
  have ai : a=i := by
    rcases lt_trichotomy (a-i-q*(b-j)) 0 with k|k|k
    · linarith [mul_le_mul_of_nonneg_left (show a-i-q*(b-j) ≤ -1 by omega) hp.le]
    · rw [k,mul_zero] at dz; omega
    · linarith [mul_le_mul_of_nonneg_left (show 1 ≤ a-i-q*(b-j) by omega) hp.le]
  subst a
  exact ⟨rfl,mul_left_cancel₀ hp.ne' (show N*b=N*j by linarith)⟩

structure Grid (h : ℕ) where
  t : ℤ
  C : ℤ
  N : ℤ
  q : ℤ
  T : ℤ
  Y : ℤ
  w : ℤ
  ht : 1 ≤ t
  hp : 0 < N
  he : N=t*q+1
  pt : 0 < T
  hl : C*N*T+w ≤ h
  hu : (h:ℤ) ≤ T*(N^2+(C-t-1)*N)-w

variable {h : ℕ}
def Grid.left (g : Grid h) (i : ℤ) := g.Y+g.T*g.t*i
def Grid.right (g : Grid h) (j : ℤ) := g.Y+g.T*(g.C*g.N+g.N*j)

theorem lift_iff (g : Grid h) (x y : ℤ) (lo : -g.w ≤ y-x) (hi : y-x ≤ g.w)
    (cong : g.T ∣ (h:ℤ)-(y-x)) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < g.N ∧ 0 ≤ j ∧ j < g.N ∧
      (h:ℤ) = g.right j+y-(g.left i+x) ∧
      ∀ a b : ℤ, 0 ≤ a → a < g.N → (h:ℤ) = g.right b+y-(g.left a+x) →
        a=i ∧ b=j := by
  obtain ⟨l,e⟩ := cong
  have ll : g.C*g.N ≤ l := by
    apply le_of_mul_le_mul_left _ g.pt
    linarith [g.hl]
  have ul : l ≤ g.N^2+(g.C-g.t-1)*g.N := by
    apply le_of_mul_le_mul_left _ g.pt
    linarith [g.hu]
  obtain ⟨i,j,a,b,c,d,m,u⟩ := progression g.ht g.hp g.he ll ul
  refine ⟨i,j,a,b,c,d,?_,?_⟩
  · unfold Grid.left Grid.right
    rw [m] at e
    linarith
  · intro a b al au eq
    apply u a b al au
    apply mul_left_cancel₀ g.pt.ne'
    unfold Grid.left Grid.right at eq
    linarith

/-- The four groups used by a V1-to-V2 residue. L and C here are
    translated label origins, not cardinality constants. -/
structure Groups (U V : Finset ℤ) (M D K : ℕ) (R S : Finset (Filler.Coord D))
    (g : Grid h) (L P C z : ℤ) : Prop where
  red : ∀ a : ℤ, 0 ≤ a → a < g.N → ∀ b, Rfull M K R b → g.left a+L+b ∈ U
  blue : ∀ b : ℤ, 0 ≤ b → b < g.N → ∀ s, Sfull M K S s →
    ∀ i : ℤ, 0 ≤ i → i < 5 → g.right b+(s+n D K*z*i) ∈ U
  left : ∀ f ∈ Filler.F D, P+f ∈ V
  right : ∀ j : ℤ, 0 ≤ j → j < z → ∀ x ∈ Filler.G, C+n D K*j+x ∈ V

variable {U V : Finset ℤ} {M D K : ℕ} {R S : Finset (Filler.Coord D)}
variable {g : Grid h} {L P C z t i j : ℤ}

/-- A single lift is shared by all low solutions. Reflecting the two
    V-labels therefore produces two uninterrupted runs in the other ruler. -/
theorem paired_runs (H : Good M D R S) (G : Groups U V M D K R S g L P C z)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) (v : ℤ)
    (lo : -g.w ≤ C+rare D K t z i j-(L+P)) (up : C+rare D K t z i j-(L+P) ≤ g.w)
    (cong : g.T ∣ (h:ℤ)-(C+rare D K t z i j-(L+P))) :
    0 < (Lower.bin (add U V) h).card ∧
    ∃ x : ℤ, ∀ k ∈ Filters.win ((M:ℤ)/4),
      x+k ∈ add U (rev V v) ∧ x+(h:ℤ)+k ∈ add U (rev V v) := by
  obtain ⟨a,b,al,au,bl,bu,eq,_⟩ := lift_iff g _ _ lo up cong
  have e : (h:ℤ) = g.right b + C + rare D K t z i j - (g.left a+L+P) := by omega
  have pts (x : ℤ) (hx : x ∈ X M) :
      let w := code D t i j x
      g.left a+L+w.b ∈ U ∧ g.right b+(w.s+n D K*z*i) ∈ U ∧
        P+w.f ∈ V ∧ C+n D K*j+w.g ∈ V := by
    obtain ⟨f1,f2,f3,f4,_⟩ := valid_code H ht ht' hi hi' hj hj' hx
    exact ⟨G.red a al au _ f1,G.blue b bl bu _ f2 _ hi hi',G.left _ f3,G.right _ hj hj' _ f4⟩
  constructor
  · have hm := H.1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X M).card by rw [X_card hm]; omega)
    obtain ⟨u1,u2,v1,v2⟩ := pts x hx
    let w := code D t i j x
    let l := g.left a+L+w.b+(P+w.f)
    let r := g.right b+(w.s+n D K*z*i)+(C+n D K*j+w.g)
    have diff : r-l=(h:ℤ) := by
      unfold r l w code
      dsimp
      unfold rare at e
      linarith
    apply card_pos.mpr
    exact ⟨(l,r),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨put u1 v1,put u2 v2⟩,show l ≤ r by omega⟩,
      show (r-l).toNat = h by omega⟩⟩
  · apply DigitLink.fit_of_run H (l:=g.left a+L+v-C-n D K*j)
      (r:=g.right b+v-P+rare D K t z i j-n D K*j) _ (by omega)
    intro x hx
    obtain ⟨u1,u2,v1,v2⟩ := pts x hx
    have f := put u1 (flip v v2)
    have s := put u2 (flip v v1)
    simp only [code,rare] at f s ⊢
    constructor
    · convert f using 1
      ring
    · convert s using 1
      ring

#print axioms progression
#print axioms lift_iff
#print axioms paired_runs
end Lift

