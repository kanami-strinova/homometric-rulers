import ShapeTail
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

/-- One entry of the finite expansion. Orthogonality and the projected
    power estimate are hypotheses, as are the hook and branching inputs
    in the width case. No estimate on the output cost is assumed. -/
structure Piece (n k B : ℕ) (A₀ L R t cost : ℝ) where
  b : ℕ
  d : ℕ
  a : ℕ
  j : ℕ
  l : ℕ
  p : ℕ
  r : ℕ
  s : ℕ
  lam : Fin b → ℕ
  row : Fin l → Fin b
  col : Fin l → ℕ
  mono : Antitone lam
  fits : ∀ i, lam i ≤ d
  box : ∀ i, col i < lam (row i)
  hm : n/32 ≤ b
  hd : n/32 ≤ d
  pos : 0 < area lam
  ha : a ≤ area lam
  hk : area lam ≤ k
  eq : j+l=k
  z : ℝ
  choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam
  nz : z ≠ 0
  x : Fin p → ℝ
  nn : ∀ i, 0 ≤ x i
  small : ∀ i, x i ≤ A₀/2
  trace : (∑ i, x i) ≤ (B*n:ℕ)*A₀
  A : Fin r → Fin s → ℝ
  y : Fin s → ℝ
  P : (Fin r → Fin s → ℝ) → Fin r → Fin s → ℝ
  Q : (Fin r → ℝ) → Fin r → ℝ
  hp : orthogonal P
  hq : finalOrthogonal Q
  proj : energy y ≤ dimension row col * schur row col x
  input : (k.factorial*massSq A ≤ R^2 * (t^2)^k * (n:ℝ)^k) ∨
    (∃ (g fnu fxi snu sxi : ℝ) (u v : Fin j → ℕ), (∀ i, v i < n/32) ∧
      0 < fnu ∧ 0 ≤ g ∧ dimension row col * fnu ≤ fxi ∧ sxi ≤ atOne n row col * snu ∧
      g * fxi = sxi ∧ j.factorial * snu = fnu * content n u v ∧
      massSq A ≤ R^2 * (t^2)^k * g)
  value : (n:ℝ)^j * cost^2 =
    j.factorial * L^j * energy (block (z * (area lam).choose a * k.choose (area lam)) A y P Q)

variable {n k B b : ℕ} {A₀ L R t cost : ℝ}

def smallScale (B : ℕ) (A₀ L t : ℝ) : Prop :=
  let S := A₀*2^(256*B)
  64 * t^2 * L * 2^65 * S ≤ (1/8192:ℝ)^2 ∧
    64 * t^2 * L * 2 * S * S ≤ (1/8192:ℝ)^2

theorem estimate (a : Piece n k B A₀ L R t cost)
    (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (large : 2 ≤ A₀)
    (bp : 1 ≤ B) (tiny : smallScale B A₀ L t) :
    n/32 < k ∧ cost ≤ R*(1/8192:ℝ)^k := by
  obtain ⟨support,rwgt,cwgt⟩ := both_directions (A:=a.A) (j:=a.j)
    a.lam a.mono a.fits a.row a.col a.box a.hm a.hd a.pos a.ha a.hk
    (by rw [Fintype.card_fin,a.eq]) a.choice a.nz a.x large bp a.nn a.small a.trace
    a.hp a.hq a.proj hl R t
  refine ⟨support,?_⟩
  have pass {u : ℝ} (su : u ≤ (1/8192:ℝ)^2) (nu : 0 ≤ u)
      (e : (n:ℝ)^a.j * cost^2 ≤ (n:ℝ)^a.j * R^2 * u^k) : cost ≤ R*(1/8192:ℝ)^k := by
    rw [mul_assoc] at e
    exact magnitude hr su nu (le_of_mul_le_mul_left e (by positivity))
  have l0 : 0 ≤ L := by linarith
  have a0 : 0 ≤ A₀ := by linarith
  rcases a.input with row|⟨g,fnu,fxi,snu,sxi,u,v,low,fn,gx,subdim,submult,h₁,h₂,coef⟩
  · exact pass tiny.1 (by positivity) (a.value.trans_le (rwgt row))
  · exact pass tiny.2 (by positivity) (a.value.trans_le
      (cwgt g fnu fxi snu sxi u v low fn gx subdim submult h₁ h₂ coef))

/-- Total weighted norm majorant for arbitrary polynomial truncations. Each
    degree is indexed without duplicates by four degrees and four diagrams.
    An identification of a specific polynomial translation with this finite
    expansion is separate from the estimate. -/
theorem polynomial (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (large : 2 ≤ A₀)
    (bp : 1 ≤ B) (tiny : smallScale B A₀ L t)
    (d : ℕ) (E : ℕ → Type) [∀ k, Fintype (E k)]
    (labels : ∀ k, E k → Label b k) (single : ∀ k, Function.Injective (labels k))
    (w : ∀ k, E k → ℝ) (pieces : ∀ k i, Piece n k B A₀ L R t (w k i)) :
    (∑ k ∈ range d, ∑ i, w k i) ≤ R*(1/2:ℝ)^(n/32) := by
  let m := n/32
  have low (k : ℕ) (h : k ≤ m) : (∑ i, w k i) = 0 :=
    sum_eq_zero fun i _ => False.elim ((not_lt_of_ge h)
      (estimate (pieces k i) hn hr hl large bp tiny).1)
  by_cases cut : d ≤ m+1
  · rw [sum_eq_zero (fun k hk => low k (by have := mem_range.mp hk;omega))]
    positivity
  have eq : d=m+1+(d-(m+1)) := by omega
  rw [eq,sum_range_add, sum_eq_zero (fun k hk => low k (by have := mem_range.mp hk;omega)),
    zero_add]
  exact tail m _ E labels single w hr
    (fun k _ i => (estimate (pieces k i) hn hr hl large bp tiny).2)

#print axioms estimate
#print axioms polynomial
end PriorCheck.Shape
