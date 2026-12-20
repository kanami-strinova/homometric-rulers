import DiagramTrace
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape

abbrev Coord (mu : Fin b → ℕ) (p q : ℕ) :=
  (Cell mu → Fin p) × (Cell mu → Fin q)

def swaps (mu : Fin b → ℕ) (p q : ℕ) : Action (Cell mu) (Coord mu p q) :=
  rowSwap (Cell mu) (Fin p) (Fin q)

/-- Mixed row/width data on the matrix tensor basis. The projected tensor is
    defined by the input matrix and basis. There is no assumed trace bound,
    numerical branching comparison, character formula, or hook identity. -/
structure Concrete (n k B : ℕ) (A₀ L R t cost : ℝ) where
  b : ℕ
  d : ℕ
  a : ℕ
  j : ℕ
  p : ℕ
  q : ℕ
  s : ℕ
  lam : Fin b → ℕ
  mu : Fin b → ℕ
  xi : Fin b → ℕ
  nu : Fin b → ℕ
  mono : Antitone lam
  fits : ∀ i, lam i ≤ d
  sub : ∀ i, mu i ≤ lam i
  hm : n/32 ≤ b
  hd : n/32 ≤ d
  pos : 0 < area lam
  ha : a ≤ area lam
  hk : area lam ≤ k
  eq : j+area mu=k
  xeq : area xi = k
  veq : area nu = j
  z : ℝ
  choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam
  nz : z ≠ 0
  x : Fin p → ℝ
  X : Fin p → Fin q → ℝ
  basis : BasisData mu (Fin p) (Fin s)
  gramX : Gram X x
  small : ∀ i, x i ≤ A₀/2
  trace : (∑ i, x i) ≤ (B*n:ℕ)*A₀
  A : Coord nu p q → Coord mu p q → ℝ
  P : (Coord nu p q → Coord mu p q → ℝ) → Coord nu p q → Coord mu p q → ℝ
  Q : (Coord nu p q → ℝ) → Coord nu p q → ℝ
  hp : orthogonal P
  hq : finalOrthogonal Q
  input : rowBound n k R t A ∨ Nonempty
    (ColumnData n mu xi nu R t (swaps mu p q) (swaps nu p q) A (imagePower basis.V X) P Q)
  value : (n:ℝ)^j * cost^2 =
    j.factorial * L^j * energy (block (z * (area lam).choose a * k.choose (area lam))
      A (imagePower basis.V X) P Q)

variable {n k B b : ℕ} {A₀ L R t cost : ℝ}

theorem concrete_bound (a : Concrete n k B A₀ L R t cost)
    (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (large : 2 ≤ A₀)
    (bp : 1 ≤ B) (tiny : smallScale B A₀ L t) :
    n/32 < k ∧ cost ≤ R*(1/8192:ℝ)^k :=
  estimate a.lam a.mu a.xi a.nu a.mono a.sub a.fits a.eq a.xeq a.veq a.hm a.hd
    a.pos a.ha a.hk a.choice a.nz a.x large bp (diag a.gramX) a.small a.trace
    a.hp a.hq (projected a.gramX a.basis) hl hr hn tiny a.input a.value

theorem concrete_polynomial (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (large : 2 ≤ A₀)
    (bp : 1 ≤ B) (tiny : smallScale B A₀ L t)
    (d : ℕ) (E : ℕ → Type) [∀ k, Fintype (E k)]
    (labels : ∀ k, E k → Label b k) (single : ∀ k, Function.Injective (labels k))
    (w : ∀ k, E k → ℝ) (pieces : ∀ k i, Concrete n k B A₀ L R t (w k i)) :
    (∑ k ∈ range d, ∑ i, w k i) ≤ R*(1/2:ℝ)^(n/32) := by
  let m := n/32
  have low (k : ℕ) (h : k ≤ m) : (∑ i, w k i) = 0 :=
    sum_eq_zero fun i _ => False.elim ((not_lt_of_ge h)
      (concrete_bound (pieces k i) hn hr hl large bp tiny).1)
  by_cases cut : d ≤ m+1
  · rw [sum_eq_zero (fun k hk => low k (by have := mem_range.mp hk;omega))]
    positivity
  have eq : d=m+1+(d-(m+1)) := by omega
  rw [eq,sum_range_add, sum_eq_zero (fun k hk => low k (by have := mem_range.mp hk;omega)),
    zero_add]
  exact tail m _ E labels single w hr
    (fun k _ i => (concrete_bound (pieces k i) hn hr hl large bp tiny).2)

theorem concrete_series (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (large : 2 ≤ A₀)
    (bp : 1 ≤ B) (tiny : smallScale B A₀ L t)
    (E : ℕ → Type) [∀ k, Fintype (E k)]
    (labels : ∀ k, E k → Label b k) (single : ∀ k, Function.Injective (labels k))
    (w : ∀ k, E k → ℝ) (nn : ∀ k i, 0 ≤ w k i)
    (pieces : ∀ k i, Concrete n k B A₀ L R t (w k i)) :
    ∃ total, total ≤ R*(1/2:ℝ)^(n/32) ∧ SeriesLimit (fun k => ∑ i, w k i) total :=
  limit_of_partial _ (fun k => sum_nonneg fun i _ => nn k i) _
    (fun d => concrete_polynomial hn hr hl large bp tiny d E labels single w pieces)

#print axioms concrete_bound
#print axioms concrete_series
end PriorCheck.Branch