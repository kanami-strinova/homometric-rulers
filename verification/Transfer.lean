import Geometry
namespace LiftGrid
variable {D M T a j : ℤ}

/-- The integer just above ceil(sqrt n) works in the divisibility branch. -/
theorem avoid {n u : ℤ} (n0 : 0 < n) (pos : 0 < u) (sq : n ≤ u^2)
    (div : u ∣ n) : ¬(u+1) ∣ n := by
  rintro ⟨k,hk⟩
  obtain ⟨l,hl⟩ := div
  have eq : n = u*(u+1)*(l-k) := by
    linarith only [congrArg (fun x => (u+1)*x) hl,congrArg (fun x => u*x) hk]
  have h : 0 < u*(u+1) := by positivity
  by_cases t : 0 < l-k
  · have lo := mul_le_mul_of_nonneg_left (show 1 ≤ l-k by omega) h.le
    nlinarith
  have lo := mul_nonpos_of_nonneg_of_nonpos h.le (show l-k ≤ 0 by omega)
  linarith

structure Good (D M T a j : ℤ) : Prop where
  low : 1 ≤ D
  width : M = 2*D+1
  radix : 2 ≤ a
  rows : 1 ≤ j
  left : j*a*M + M ≤ T
  right : T < j*a*M + a*M

def block (M T a j p : ℤ) : Prop :=
  (∃ i, 0 ≤ i ∧ i < a ∧ p=i*M) ∨
  (∃ i, 1 ≤ i ∧ i ≤ j ∧ p=i*a*M) ∨ p=T

lemma nonterminal (g : Good D M T a j) {p : ℤ} (hp : block M T a j p) (n : p≠T) :
    ∃ i, 0 ≤ i ∧ i ≤ j*a ∧ p=i*M := by
  have u := g.radix
  rcases hp with ⟨i,l,r,e⟩|⟨i,l,r,e⟩|e
  · exact ⟨i,l,by nlinarith [g.rows],e⟩
  · exact ⟨i*a,by positivity,mul_le_mul_of_nonneg_right r (by omega),e⟩
  · exact (n e).elim

theorem spacing (g : Good D M T a j) {p q : ℤ} (hp : block M T a j p)
    (hq : block M T a j q) (lt : p<q) : p+M ≤ q := by
  have m : 0 < M := by linarith [g.width,g.low]
  have b : ∀ x, block M T a j x → x ≠ T → x+M ≤ T := by
    intro x hx h
    obtain ⟨i,_,r,rfl⟩ := nonterminal g hx h
    linarith [mul_le_mul_of_nonneg_right r m.le,g.left]
  by_cases e : q=T
  · subst q; exact b p hp lt.ne
  have f : p≠T := by linarith [b q hq e]
  obtain ⟨i,_,_,rfl⟩ := nonterminal g hp f
  obtain ⟨k,_,_,rfl⟩ := nonterminal g hq e
  have t : i<k := lt_of_mul_lt_mul_right lt m.le
  linarith [mul_le_mul_of_nonneg_right (show i+1 ≤ k by omega) m.le]

theorem unique (g : Good D M T a j) {p q x y : ℤ} (hp : block M T a j p)
    (hq : block M T a j q) (hx : 0 ≤ x ∧ x ≤ D) (hy : 0 ≤ y ∧ y ≤ D)
    (eq : x+p = y+q) : x=y ∧ p=q := by
  rcases lt_trichotomy p q with l|l|l
  · have := spacing g hp hq l; have := g.width; omega
  · omega
  · have := spacing g hq hp l; have := g.width; omega

lemma divAround {x : ℤ} (g : Good D M T a j) (u : 0 ≤ x+D) :
    ∃ i, 0 ≤ i ∧ i*M ≤ x+D ∧ x+D < i*M+M := by
  have m : 0 < M := by linarith [g.width,g.low]
  have r := Int.emod_nonneg (x+D) m.ne'
  have b := Int.emod_lt_of_pos (x+D) m
  have t := Int.emod_add_ediv (x+D) M
  exact ⟨(x+D)/M,Int.ediv_nonneg u m.le,by linarith,by linarith⟩

/-- Coverage has no divisibility exceptions. The sign of u is arbitrary. -/
theorem cover (g : Good D M T a j) {h : ℤ} (hl : 0 ≤ h) (hu : h ≤ T+D) :
    ∃ p q u, block M T a j p ∧ block M T a j q ∧ -D ≤ u ∧ u ≤ D ∧ h = q-p+u := by
  have m : 0 < M := by linarith [g.width,g.low]
  have a0 := g.radix
  have ap : 0 < a := by omega
  have w := g.width
  obtain ⟨k,l,r,s⟩ := divAround (x:=h) g (by linarith [g.low])
  by_cases t : k ≤ j*a
  · by_cases e : k=0
    · subst k
      have z : block M T a j 0 := .inl ⟨0,le_rfl,ap,by ring⟩
      exact ⟨0,0,h,z,z,by linarith [g.low],by linarith,by ring⟩
    let i := (k-1)/a+1
    have lower : 1 ≤ i := by
      unfold i; have := Int.ediv_nonneg (show 0 ≤ k-1 by omega) ap.le; omega
    have ra : 0 ≤ i*a-k ∧ i*a-k < a := by
      unfold i
      have z := Int.emod_add_ediv (k-1) a
      constructor <;> linarith [Int.emod_lt_of_pos (k-1) ap,Int.emod_nonneg (k-1) ap.ne']
    have upper : i≤j := by
      by_contra! n
      have := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) ap.le
      linarith
    exact ⟨(i*a-k)*M,i*a*M,h-k*M,.inl ⟨_,ra.1,ra.2,rfl⟩,.inr (.inl ⟨_,lower,upper,rfl⟩),
      by linarith,by linarith,by ring⟩
  obtain ⟨i,li,ri,si⟩ := divAround (x:=T-h) g (by linarith)
  have small : i < a := by
    have z := mul_le_mul_of_nonneg_right (show j*a+1 ≤ k by omega) m.le
    by_contra! e
    linarith [mul_le_mul_of_nonneg_right e m.le,g.right]
  exact ⟨i*M,T,h-(T-i*M),.inl ⟨_,li,small,rfl⟩,.inr (.inr rfl),
      by linarith,by linarith,by ring⟩
#print axioms avoid
#print axioms unique
#print axioms cover
end LiftGrid

