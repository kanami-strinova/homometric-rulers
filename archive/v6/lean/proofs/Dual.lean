import Rectangle
import Envelope

open Finset Rectangle
noncomputable section
namespace Joint
def dot (r s : ℤ) (P R : Kernel) : ℝ :=
  ∑ i ∈ run r, ∑ x ∈ run s, P i x * R i x

def transport (r s : ℤ) (P A B : Kernel) : Kernel :=
  fun u v => ∑ i ∈ run r, ∑ x ∈ run s, P i x * A i u * B x v

def gram (r : ℤ) (A B : Kernel) : Kernel :=
  fun i j => ∑ u ∈ run (r+1), A i u * B j u

lemma move (r s t p : ℤ) (P A B Z : Kernel) :
    dot t p (transport r s P A B) Z =
    dot r s P (fun i x => ∑ u ∈ run t, ∑ v ∈ run p, A i u * B x v * Z u v) := by
  unfold dot transport
  simp_rw [sum_mul,mul_sum]
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

lemma compose (r s : ℤ) (A B C D R : Kernel) (i x : ℤ) :
    (∑ u ∈ run (r+1), ∑ v ∈ run (s+1), A i u * B x v * transport r s R C D u v) =
    act r s (gram r A C) (gram s B D) R i x := by
  unfold transport act gram
  simp_rw [mul_sum,sum_mul]
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro v _
  ring

lemma product (r s : ℤ) (P A B R C D : Kernel) :
    dot (r+1) (s+1) (transport r s P A B) (transport r s R C D) =
      dot r s P (act r s (gram r A C) (gram s B D) R) := by
  rw [move]
  simp_rw [compose]

def stepVec (i u : ℤ) : ℝ := (if u ≤ i then 1 else 0)
def edge (i u : ℤ) : ℝ := (if u=i then 1 else 0) - (if u=i+1 then 1 else 0)
def center (n : ℤ) (i u : ℤ) : ℝ := stepVec i u - i/((n:ℝ)+1)

lemma card_run {n : ℤ} (hn : 0 ≤ n) :
    ((run n).card:ℝ) = (n:ℝ) := by
  simp [run]
  exact_mod_cast Int.toNat_of_nonneg hn

lemma step_sum {n i : ℤ} (hi : i ∈ run n) :
    ∑ u ∈ run (n+1), stepVec i u = (i:ℝ) := by
  have hp := mem_seg.mp hi
  have e : (run (n+1)).filter (fun u => u ≤ i) = run i := by
    ext u
    simp [run]
    omega
  simp only [stepVec,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]
  exact card_run (by omega)

lemma cross_gram {n i j : ℤ} (hi : i ∈ run n) (_hj : j ∈ run n) :
    gram n edge (center n) i j = if j = i then 1 else 0 := by
  have hp := mem_seg.mp hi
  have h1 : i ∈ run (n+1) := by simp [run]; omega
  have h2 : i+1 ∈ run (n+1) := by simp [run]; omega
  simp [gram,edge,sub_mul,sum_sub_distrib,h1,h2,center,stepVec]
  split_ifs <;> first | ring1 | omega

lemma center_gram {n i j : ℤ} (hi : i ∈ run n) (hj : j ∈ run n) :
    gram n (center n) (center n) i j = G n i j / 2 := by
  have hp := mem_seg.mp hi
  have hq := mem_seg.mp hj
  have hmin : min i j ∈ run n := by simp [run]; omega
  have hstep (u : ℤ) : stepVec i u * stepVec j u = stepVec (min i j) u := by
    simp [stepVec]
    split_ifs <;> norm_num
    all_goals omega
  have hpos : (0:ℝ) < (n:ℝ)+1 := by exact_mod_cast (show 0 < n+1 by omega)
  unfold gram center
  simp_rw [sub_mul,mul_sub,hstep,sum_sub_distrib,← sum_mul,← mul_sum]
  rw [step_sum hi,step_sum hj,step_sum hmin]
  simp only [sum_const,nsmul_eq_mul,card_run (show 0 ≤ n+1 by omega),G, Int.cast_add,Int.cast_one]
  field_simp
  ring

def features (r s : ℤ) (R : Kernel) := transport r s R (center r) (center s)
def innovations (r s : ℤ) (P : Kernel) := transport r s P edge edge

theorem paired_dot (r s : ℤ) (P R : Kernel) :
    dot (r+1) (s+1) (innovations r s P) (features r s R) = dot r s P R := by
  unfold features innovations
  rw [product]
  unfold dot
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro x hx
  congr 1
  unfold act
  have c (j : ℤ) : ∑ y ∈ run s, R j y * gram s edge (center s) x y = R j x := by
    rw [sum_congr rfl (g:=fun y => R j y * (if y=x then 1 else 0))
      (fun y hy => by rw [cross_gram hx hy])]
    simp [hx]
  simp_rw [c]
  rw [sum_congr rfl (g:=fun j => R j x * (if j=i then 1 else 0))
    (fun j hj => by rw [cross_gram hi hj])]
  simp [hi]

theorem features_energy (r s : ℤ) (R : Kernel) :
    4 * dot (r+1) (s+1) (features r s R) (features r s R) =
    energy r s (G r) (G s) R := by
  unfold features
  rw [product,energy_act]
  unfold dot act
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro y hy
  rw [center_gram hi hj,center_gram hx hy]
  ring

lemma test_square (r s : ℤ) (P R : Kernel) (v : ℝ) :
    32*v*dot r s P R ≤
    dot (r+1) (s+1) (innovations r s P) (innovations r s P)
      + 64*v^2 * energy r s (G r) (G s) R := by
  rw [← paired_dot r s P R,← features_energy r s R]
  unfold dot
  simp_rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x _
  linarith only [sq_nonneg (innovations r s P i x - 16*v*features r s R i x)]

/-- Coordinates are counted within rectangular run pairs. The offset equals
the first run's origin minus the second run's origin. -/
structure Runs (ι : Type) where
  rect : Finset ι
  r : ι → ℤ
  s : ι → ℤ
  off : ι → ℤ
  hr : ∀ i ∈ rect, 0 ≤ r i
  hs : ∀ i ∈ rect, 0 ≤ s i

variable {ι : Type}
namespace Runs
variable (U : Runs ι)
def shift (i : ι) (a : ℕ) := (a:ℤ) + U.off i
def count (a : ℕ) : ℝ := ∑ i ∈ U.rect, (len (U.r i) (U.s i) (U.shift i a) : ℝ)
def diag (i : ι) (a : ℕ) : Kernel := fun x y => spike (U.shift i a) (y-x)
def lag (P : ι → Kernel) (a : ℕ) :=
  ∑ i ∈ U.rect, dot (U.r i) (U.s i) (P i) (U.diag i a)
def cost (P : ι → Kernel) :=
  ∑ i ∈ U.rect, dot (U.r i+1) (U.s i+1)
    (innovations (U.r i) (U.s i) (P i)) (innovations (U.r i) (U.s i) (P i))
def mult (i : ι) (g h j : ℕ) :=
  (mass (U.r i) (U.s i) (U.shift i g) (U.shift i h) (U.shift i j) : ℝ)
def e (i : ι) (g h j : ℕ) :=
  quadratic (U.r i) (U.s i) (U.shift i g) (U.shift i h) (U.shift i j)

lemma sum_mult (g h j : ℕ) :
    ∑ i ∈ U.rect, U.mult i g h j = U.count g + U.count h + U.count j := by
  simp only [mult, mass, count, Int.cast_add, sum_add_distrib]

lemma local_bound (i : ι) (hmem : i ∈ U.rect) (g h j : ℕ) (gh : g < h) (hj : h < j) :
    U.e i g h j ≤ 48*(U.mult i g h j)^3*((j:ℝ)-g) ∧
    U.e i g h j ≤ 48*U.mult i g h j*((j:ℝ)-g)^3 := by
  have a := rectangle_bound (U.hr i hmem) (U.hs i hmem)
    (show U.shift i g < U.shift i h by unfold shift; omega)
    (show U.shift i h < U.shift i j by unfold shift; omega)
  have eq : (U.shift i j:ℝ) - U.shift i g = (j:ℝ)-g := by
    unfold shift
    push_cast
    ring
  rw [eq] at a
  exact ⟨(le_abs_self _).trans a.1, (le_abs_self _).trans a.2⟩

lemma three_test (P : ι → Kernel) (g h j : ℕ) (v : ℝ)
    (hg : U.lag P g = 0) (hh : U.lag P h = 1/2) (hj : U.lag P j = 0)
    (pv : 0 < v) (cap : U.cost P ≤ 8*v) :
    1 ≤ 8*v*(∑ i ∈ U.rect, U.e i g h j) := by
  let a := ((j:ℝ)-h)/((j:ℝ)-g)
  let R := fun i => triple (U.shift i g) (U.shift i h) (U.shift i j) a
  have test : (∑ i ∈ U.rect, dot (U.r i) (U.s i) (P i) (R i)) = 1/2 := by
    have eq : (∑ i ∈ U.rect, dot (U.r i) (U.s i) (P i) (R i)) =
        U.lag P h - a * U.lag P g - (1-a)*U.lag P j := by
      unfold lag dot
      simp_rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      simp only [R,triple,diag]
      ring
    rw [eq,hg,hh,hj]
    ring
  have step : 32*v*(∑ i ∈ U.rect, dot (U.r i) (U.s i) (P i) (R i)) ≤
      U.cost P + 64*v^2*(∑ i ∈ U.rect, U.e i g h j) := by
    unfold cost
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have eq : ((U.shift i j:ℝ) - U.shift i h)/((U.shift i j:ℝ)-U.shift i g) = a := by
      unfold a shift
      push_cast
      ring
    unfold e quadratic
    rw [eq]
    exact test_square (U.r i) (U.s i) (P i) (R i) v
  rw [test] at step
  apply le_of_mul_le_mul_left _ pv
  linarith

/-- Reduction at the interface to the statistical model.
  For each positive lag take a feasible quadratic estimator. Its directed
  diagonal weight is 1/2 there and zero on the other positive lags.
  The innovation energy is twice its boundary variance, bounded here by
  eight times the true optimal variance. This formulation has no free
  hypothesis on triples, on class sums or on the growth exponent. -/
theorem joint_power {n : ℕ} {s : Finset ℕ} {A B Q : ℝ} {v w : ℕ → ℝ}
    (u : ∀ i ∈ s, (i:ℝ) ≤ n ∧ 1 ≤ U.count i ∧ U.count i ≤ n ∧
      0 < v i ∧ 0 ≤ w i ∧ w i ≤ 2/(n:ℝ))
    (witness : ∀ h ∈ s, ∃ P : ι → Kernel,
      U.cost P ≤ 8*v h ∧ ∀ i ∈ s, U.lag P i = if i=h then 1/2 else 0)
    (q : 1 ≤ Q) (qd : Q ≤ n)
    (pa : 0 ≤ A) (pb : 0 < B) (floorB : 1 ≤ 6*Q*B)
    (num : A ≤ 8*(1/(n:ℝ) + ∑ i ∈ s, w i / U.count i))
    (den : ∑ i ∈ s, w i * v i ≤ B) :
    (A/B)^5 ≤ (8*(1728*48+198))^5 * 32^3 * Q^3 := by
  classical
  have bounds : ∀ i ∈ s, (i:ℝ) ≤ n ∧ 1 ≤ U.count i ∧ U.count i ≤ n ∧
      0 ≤ v i ∧ 0 ≤ w i ∧ w i ≤ 2/(n:ℝ) := by
    intro i hi
    obtain ⟨a,b,c,d,e,f⟩ := u i hi
    exact ⟨a,b,c,d.le,e,f⟩
  have data : ∀ g ∈ s, ∀ h ∈ s, ∀ j ∈ s, g < h → h < j →
      Nonempty (BlockTest (U.count g) (U.count h) (U.count j) ((j:ℝ)-g) (v h) 48 ι) := by
    intro g gs h hs j js gh hj
    obtain ⟨P,cap,obs⟩ := witness h hs
    have hg := obs g gs
    have hh := obs h hs
    have h' := obs j js
    rw [if_neg gh.ne] at hg
    rw [if_pos rfl] at hh
    rw [if_neg hj.ne'] at h'
    have step := U.three_test P g h j (v h) hg hh h' (u h hs).2.2.2.1 cap
    refine ⟨⟨U.rect,fun i => U.mult i g h j, fun i => U.e i g h j,
      2*(∑ i ∈ U.rect, U.e i g h j), ?_, (U.sum_mult g h j).le,
      fun i hi => (U.local_bound i hi g h j gh hj).1,
      fun i hi => (U.local_bound i hi g h j gh hj).2, le_rfl, ?_⟩⟩
    · intro i _
      unfold mult
      exact Int.cast_nonneg.mpr (mass_nonneg ..)
    · linarith
  exact fromBlocks bounds (fun g gs h hs j js gh hj =>
    Classical.choice (data g gs h hs j js gh hj)) (by norm_num) q qd pa pb floorB num den

end Runs

#print axioms center_gram
#print axioms paired_dot
#print axioms features_energy
#print axioms test_square
#print axioms Runs.three_test
#print axioms Runs.joint_power
end Joint
