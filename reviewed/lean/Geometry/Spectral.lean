import PairCounts
namespace ThreeLag.Families
noncomputable section
open Finset
variable {S T : R} {d h : ℕ}

def power (S : R) (x : ℕ → ℝ) := ∑ i ∈ S, (x i)^2
def extend (S : R) (x : ℕ → ℝ) (i : ℕ) : ℝ := if i ∈ S then x i else 0
def Above (S : R) (t : ℕ → ℝ) (g : ℝ) := ∀ x, g * power S x ≤ Q S t x
def Below (S : R) (t : ℕ → ℝ) (g : ℝ) := ∃ x, 0 < power S x ∧ Q S t x ≤ g * power S x

lemma on_extend (S : R) (x : ℕ → ℝ) : OnRuler S (extend S x) :=
  fun _ m => if_neg m

lemma q_extend (S : R) (t x : ℕ → ℝ) : Q S t (extend S x) = Q S t x := by
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp [extend,hi,hj]

lemma powers (ns : Normal S d) (x : ℕ → ℝ) (hx : OnRuler S x) :
    power S x = energy d x := by
  have sub : S ⊆ range (d+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (ns.2.2 i hi))
  exact sum_subset sub fun i _ hi => by simp [hx i hi]

lemma energy_extend (ns : Normal S d) (x : ℕ → ℝ) :
    energy d (extend S x) = power S x := by
  rw [← powers ns _ (on_extend S x)]
  exact sum_congr rfl fun _ m => by simp [extend,m]

lemma toMatrix (ns : Normal S d) (nt : Normal T d) (sep : Separates S T d g) :
    ∃ (t : ℕ → ℝ) (h : ℕ) (C : ℝ), d ≤ 2*h ∧ h < d ∧ t 0 = 1 ∧
      (∀ l, t l ≠ 0 ↔ l = 0 ∨ l = h ∨ l = d) ∧
      Above S t g ∧ Below T t (-g) ∧ C < 3 ∧
      ∀ x, -C * power (range (d+1)) x ≤ Q (range (d+1)) t x ∧
        Q (range (d+1)) t x ≤ C * power (range (d+1)) x := by
  obtain ⟨h,a,b,h2,hh,ap,al,bp,bl,good,y,hy,ey,fy⟩ := sep
  obtain ⟨C,C3,bounds⟩ := op_bound h2 hh ap al bp bl
  have hp : 0 < h := by omega
  refine ⟨kernel d h a b,h,C,h2,hh,?_,?_,?_,⟨y,?_,?_⟩,C3,?_⟩
  · simp [kernel,show 0 ≠ d by omega,show 0 ≠ h by omega]
  · intro l
    unfold kernel
    split_ifs <;> first | omega | simp_all <;> first | omega | linarith
  · intro x
    have eq := good _ (on_extend S x)
    rwa [energy_extend ns,← compressed ns hh hp _ _ _ (on_extend S x),q_extend] at eq
  · rwa [powers nt y hy]
  · rwa [compressed nt hh hp _ _ _ hy,powers nt y hy]
  · intro x
    have normalFull : Normal (range (d+1)) d :=
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega),fun i hi =>
        Nat.le_of_lt_succ (mem_range.mp hi)⟩
    have eq := bounds (extend (range (d+1)) x)
    rwa [energy_extend normalFull,← compressed normalFull hh hp _ _ _ (on_extend _ x),q_extend] at eq

lemma Q_supported (ns : Normal S d) (hh : h < d) (hp : 0 < h)
    {t : ℕ → ℝ} (t0 : t 0 = 1) (supp : ∀ l ≤ d, t l ≠ 0 → l = 0 ∨ l = h ∨ l = d)
    (x : ℕ → ℝ) : Q S t x = Q S (kernel d h (-(t d)) (-(t h))) x := by
  have eq : ∀ l ≤ d, t l = kernel d h (-(t d)) (-(t h)) l := by
    intro l hl
    by_cases z : t l ≠ 0
    · have := supp l hl z
      unfold kernel
      split_ifs <;> first | omega | subst l; simp [t0]
    · have lt : t l = 0 := not_not.mp z
      unfold kernel
      split_ifs <;> first | omega | subst l; simp [t0] | simp [lt]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have bi := ns.2.2 _ hi
  have bj := ns.2.2 _ hj
  rw [eq _ (by unfold dist; omega)]

/-- Rayleigh-form version of the optimal uniform spectral margin. The upper bound
allows any signs, any omissions from the permitted support and every long lag. -/
theorem rayleigh :
    ∃ c : ℝ, 0 < c ∧ c^2 = 3 ∧ 0 < 7-4*c ∧
    (∀ (S T : R) (d : ℕ), Normal S d → Normal T d → Homo S T d → ¬Congruent S T d →
      ∃ (t : ℕ → ℝ) (h : ℕ) (C : ℝ), d ≤ 2*h ∧ h < d ∧ t 0 = 1 ∧
        (∀ l, t l ≠ 0 ↔ l = 0 ∨ l = h ∨ l = d) ∧
        Above S t (7-4*c) ∧ Below T t (-(7-4*c)) ∧ C < 3 ∧
        ∀ x, -C * power (range (d+1)) x ≤ Q (range (d+1)) t x ∧
          Q (range (d+1)) t x ≤ C * power (range (d+1)) x) ∧
    (∀ (g : ℝ) (t : ℕ → ℝ) (h : ℕ), 13 ≤ 2*h → h < 13 → t 0 = 1 →
        (∀ l ≤ 13, t l ≠ 0 → l = 0 ∨ l = h ∨ l = 13) →
        Above Nine.B t g → Below Nine.A t (-g) → g ≤ 7-4*c) := by
  obtain ⟨c,cp,cs,gp,lower,upper⟩ := sharp_constant
  refine ⟨c,cp,cs,gp,fun _ _ _ ns nt hm nc => toMatrix ns nt (lower _ _ _ ns nt hm nc).1,?_⟩
  intro g t h h2 hh t0 supp good bad
  have hp : 0 < h := by omega
  apply upper h (-(t 13)) (-(t h)) g h2 hh
  · intro x hx
    specialize good x
    rwa [Q_supported Nine.normal.2 hh hp t0 supp,compressed Nine.normal.2 hh hp _ _ _ hx,
      powers Nine.normal.2 x hx] at good
  · obtain ⟨x,px,fx⟩ := bad
    refine ⟨extend Nine.A x,on_extend _ _,by rwa [energy_extend Nine.normal.1],?_⟩
    rw [energy_extend Nine.normal.1,
      ← compressed Nine.normal.1 hh hp _ _ _ (on_extend _ _), q_extend,
      ← Q_supported Nine.normal.1 hh hp t0 supp]
    exact fx

#print axioms rayleigh
end
end ThreeLag.Families

