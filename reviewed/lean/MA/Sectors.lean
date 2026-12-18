import Clean
import ShortSector

open Finset DirectPair Digits
noncomputable section
namespace Lower

def Edge (X : Finset ℤ) (mask : Finset ℕ) (d D n h : ℕ) : Prop :=
  (∃ (x y : ℤ) (I J : Finset ℤ), (I = Filler.F D ∨ I = Filler.G) ∧
    (J = Filler.F D ∨ J = Filler.G) ∧ Margins.block X mask x I ∧
    Margins.block X mask y J ∧ -(n:ℤ) ≤ 2*((h:ℤ)-(y-x)) ∧ 2*((h:ℤ)-(y-x)) ≤ n) ∨
  (∀ q : ℤ, 0 ≤ q → (n:ℤ)*q ≤ (d:ℤ)-1-h → Margins.tails X mask d n q)

/-- This is a list of geometric proof obligations for a proposed layout.
No count of pairs at any single lag, no lower bound on the number of
good lags, and no bound on a loss is assumed. -/
structure Sectors (U V : Finset ℤ) (v : ℤ) (d M D n : ℕ) (R S : Finset (Filler.Coord D))
    (mask : Finset ℕ) (c k H : ℝ) where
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
    Clean.Raw U V M D R S h a
  rareMain : ∀ h ∈ rareSet, M < h ∧ h+M+n ≤ d ∧ (100*D) ∣ h ∧
    Nonempty (Main U V M D R S h)
  rest : ∀ h < d, h ∉ rareSet →
    ((¬ 100*D ∣ h) ∧ Nonempty (Main U V M D R S h)) ∨ Edge (add U V) mask d D n h
  edgeC : (Margins.cost:ℝ) ≤ c
  mainC : ((4*Mask.cost 20 2 2:ℕ):ℝ) ≤ c

variable {U V : Finset ℤ} {v : ℤ} {d M D n : ℕ} {R S : Finset (Filler.Coord D)}
variable {mask : Finset ℕ} {c k H : ℝ}

def Sectors.toAssembly (T : Sectors U V v d M D n R S mask c k H)
    (good : Good M D R S) (size : n=100*D*M^4)
    (aux : BudgetMask.Auxiliary D n mask) (co : BudgetMask.Colours D R S) :
    Assembly U V v d M D n R S c k H := by
  refine {
    N := T.N
    b := T.b
    P := T.P
    width := T.width
    A := T.A
    K := T.K
    W := T.W
    C := T.C
    w := T.w
    idx := T.idx
    bad := T.bad
    rareSet := T.rareSet
    direct := T.direct
    spanU := T.spanU
    spanV := T.spanV
    bsize := T.bsize
    idx_size := T.idx_size
    blocks := T.blocks
    overhead := T.overhead
    overhead_ge := T.overhead_ge
    cpos := T.cpos
    kpos := T.kpos
    ksize := T.ksize
    enough := T.enough
    lower := T.lower
    upper := T.upper
    c0 := T.c0
    large := T.large
    small := T.small
    start := T.start
    asize := T.asize
    bad_size := T.bad_size
    cut := T.cut
    select := ?_
    rareData := ?_
    remaining := ?_ }
  · intro h hs hu l a e div lo hi out
    have nn : Digits.n D (M^4) = (n:ℤ) := by
      unfold Digits.n Digits.p; exact_mod_cast size.symm
    exact Clean.select good (by rw [nn];exact lo) (by rw [nn];exact hi) div
      (T.select h hs hu l a e div lo hi out)
  · intro h hh
    obtain ⟨l,u,m,⟨g⟩⟩ := T.rareMain h hh
    exact ⟨l,u,m,g.rare_data good m⟩
  · intro h hh hr
    have dm := good.eq
    have ml := good.big
    have dn : 100*D ≤ n := by
      rw [size]
      exact Nat.le_mul_of_pos_right _ (pow_pos (show 0 < M by omega) 4)
    rcases T.rest h hh hr with ⟨no,⟨g⟩⟩ | ⟨x,y,I,J,fi,fj,l,r,lo,hi⟩ | endcap
    · have b := g.nonrare good co no
      rw [←size] at b
      apply le_trans _ (mul_le_mul_of_nonneg_right T.mainC (Nat.cast_nonneg _))
      exact_mod_cast (min_le_left n (d-h)).trans b
    · exact Margins.to_common
        (Margins.short (by omega) dn aux fi fj l r lo hi) T.edgeC
    · exact Margins.terminal_common (Margins.long aux (by omega) hh endcap) T.edgeC

#print axioms Sectors.toAssembly
end Lower

