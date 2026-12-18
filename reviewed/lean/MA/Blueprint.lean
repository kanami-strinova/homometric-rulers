import Sectors

open Finset DirectPair Digits
noncomputable section
namespace Pack

def v (n : ℕ) : ℤ := 29031431*(n:ℤ)+3
def T (n : ℕ) : ℤ := 75600*(n:ℤ)
def w (n : ℕ) : ℤ := 400*T n
def E (n d : ℕ) : ℤ := (d:ℤ)-1-v n
def g (n b : ℕ) : ℤ := 500*T n*b
def U0 (n : ℕ) (a : ℤ) : ℤ := n*(29031431+58062863*a^2+1)
def h0 (n N : ℕ) : ℤ := 4000*(N:ℤ)*T n+w n
def h1 (n N : ℕ) : ℤ := T n*((N:ℤ)^2+1999*N)-w n

structure Plan (n d : ℕ) where
  N : ℕ
  b : ℕ
  q : ℤ
  a : ℤ
  ℓ : ℤ
  Y : ℤ
  hn : 1 ≤ n
  large : 100000 ≤ N
  residue : (N:ℤ)=2000*q+1
  bpos : 0 < b
  bsize : b ≤ N
  cut : 2*(10^20)^2*2000000000*b ≤ N
  apos : 0 < a
  asize : a ≤ 4002*75600*b
  acov : 4002*75600*(N:ℤ) ≤ 58062863*a^2
  lpos : 0 < ℓ
  lsize : ℓ ≤ 30000*b
  lower : T n*(N:ℤ)^2 ≤ d
  upper : (d:ℤ) ≤ 2000000000*n*(N:ℤ)^2
  half : (d:ℤ) ≤ 2*h1 n N
  room : h1 n N + 2*n ≤ d
  terminal : (d:ℤ)-1-h1 n N < ℓ*g n b
  origin : 3*g n b + U0 n a ≤ Y
  gap : 2*g n b + U0 n a + v n < E n d - ℓ*g n b
  phase : ∀ i x k y : ℤ, 0 ≤ i → i < N → 0 ≤ k → k < ℓ →
    E n d-500*T n+1-g n b*k ≤ y → y ≤ E n d+v n-g n b*k →
    (x ≤ Y+T n*2000*i+w n ∨
      (Y+T n*(4000*N+N*i) ≤ x ∧ x ≤ Y+T n*(4000*N+N*i)+w n)) →
    x < E n d ∧ (x < y ∨ y < x)

structure Tile (M D n : ℕ) (R S : Finset (Filler.Coord D)) (V X Y : Finset ℤ) : Prop where
  digits_spec : ∃ (J : Finset ℤ) (F : ℤ → Finset ℤ), V = digits n J F ∧
    Span J 29031431 ∧ (∀ j ∈ J, F j = Filler.F D ∨ F j = Filler.G) ∧
    (∀ ν ∈ J, ∀ μ ∈ J, ν%75600 = μ%75600 → ν = μ) ∧
    (∀ ν ∈ J, ∀ μ ∈ J, -75600 < ν-μ → ν-μ < 75600 → -12 < ν-μ ∧ ν-μ < 12)
  spanV : Span V (v n)
  first : Filler.F D ⊆ V
  last : ∀ j : ℤ, 0 ≤ j → j < 12 → ∀ γ ∈ Filler.G, v n-((n:ℤ)*j+3-γ) ∈ V
  dx : PlacementV4.Direct X V
  dy : PlacementV4.Direct Y V
  bx : ∀ x ∈ add X V, 0 ≤ x ∧ x ≤ w n
  by' : ∀ x ∈ add Y V, 0 ≤ x ∧ x ≤ w n
  red : ∀ y ∈ High.label, ∀ b, Rfull M (M^4) R b → 60*(n:ℤ)*y+b ∈ X
  blue : ∀ s, Sfull M (M^4) S s → ∀ i : ℤ, 0 ≤ i → i < 5 → s+(n:ℤ)*12*i ∈ Y
  left : ∀ J : ℤ, 0 ≤ J → J < 60 → ∀ f ∈ Filler.F D, 60*(n:ℤ)*High.first J+f ∈ V
  right : ∀ x ∈ High.label, ∀ j : ℤ, 0 ≤ j → j < 12 → ∀ f ∈ Filler.G,
    60*(n:ℤ)*High.second x (Clean.idx x)+(n:ℤ)*j+f ∈ V
  xpart : ∀ x ∈ add X V, ∃ y b P j f : ℤ, y ∈ High.label ∧ Rfull M (M^4) R b ∧
    Clean.Group D P j f ∧ x=60*(n:ℤ)*(y+P)+(n:ℤ)*j+b+f
  ypart : ∀ x ∈ add Y V, ∃ s i C k t : ℤ, Sfull M (M^4) S s ∧ 0 ≤ i ∧ i < 5 ∧
    Clean.Group D C k t ∧ x=60*(n:ℤ)*C+(n:ℤ)*(12*i+k)+s+t
  pureX : ∀ x ∈ add X V, Clean.L n ≤ x → x < Clean.L n+n →
    DigitLink.left_group M (M^4) R (Clean.L n) x
  pureY : ∀ x ∈ add Y V, Clean.B n ≤ x → x < Clean.B n+60*n →
    DigitLink.right_group M (M^4) S (Clean.B n) 12 x

structure AuxiliaryPieces (D n d : ℕ) (p : Plan n d) (mask : Finset ℕ)
    (V A : Finset ℤ) : Prop where
  direct : PlacementV4.Direct A V
  spanA : Span A (E n d)
  cover : ∃ I : Finset ℤ, I.card ≤ 1000000000*p.b ∧
    ∀ x ∈ add A V, ∃ i ∈ I, i ≤ x ∧ x < i+1000000000*(n:ℤ)
  outside : ∀ y ∈ add A V, y < p.Y ∨ ∃ k : ℤ, 0 ≤ k ∧ k < p.ℓ ∧
    E n d-500*T n+1-g n p.b*k ≤ y ∧ y ≤ E n d+v n-g n p.b*k
  edge : ∀ Z : Finset ℤ, add A V ⊆ Z → ∀ h : ℕ, h < d →
    ((h:ℤ) < h0 n p.N ∨ h1 n p.N < h) → Lower.Edge Z mask d D n h

end Pack
