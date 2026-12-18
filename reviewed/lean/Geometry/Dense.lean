import Spectral

open Finset
namespace ThreeLag.Families.Dense

/-- The repeated digit set X + 27 {0,...,m}. -/
def ruler (X : R) (m : ℕ) := join X (range (m+1))
def span (m : ℕ) := 13 + 27*m
variable {X Z S T : R} {m d : ℕ}

lemma size (hx : X ∈ digits) (m : ℕ) : (ruler X m).card = 9*(m+1) := by
  rw [ruler,join_card hx,(digit_special X hx).1,card_range]

lemma bound (hx : X ∈ digits) (m : ℕ) : Normal (ruler X m) (span m) := by
  have a := digit_normal X hx
  have b : Normal (range (m+1)) m :=
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega),
      fun _ hi => Nat.le_of_lt_succ (mem_range.mp hi)⟩
  unfold ruler span
  refine ⟨by simpa using join_mem a.1 b.1, join_mem a.2.1 b.2.1, ?_⟩
  intro i hi
  obtain ⟨x,mx,y,my,rfl⟩ := join_dest hi
  have := a.2.2 x mx
  have := b.2.2 y my
  omega

lemma complete (hx : X ∈ digits) (m : ℕ) : Complete (ruler X m) (span m) := by
  intro h hh
  unfold span at hh
  unfold ruler
  obtain ⟨u,v,q,hu,hv,e,hq,eq⟩ := digit_split hh
  have hq' : q ∈ range (m+1) := mem_range.mpr (by omega)
  have h0 : 0 ∈ range (m+1) := mem_range.mpr (by omega)
  rcases e with e|e
  · obtain ⟨i,hi,hi'⟩ := digit_complete X hx v (mem_range.mpr (by omega))
    refine ⟨i+v+27*0,join_mem hi' h0,?_⟩
    rw [show i+v+27*0+h = i+27*q by omega]
    exact join_mem hi hq'
  · obtain ⟨i,hi,hi'⟩ := digit_complete X hx u (mem_range.mpr (by omega))
    refine ⟨i+27*0,join_mem hi h0,?_⟩
    rw [show i+27*0+h=i+u+27*q by omega]
    exact join_mem hi' hq'

lemma low_digit (hx : X ∈ digits) (m : ℕ) (i : ℕ) (hi : i ≤ 13) :
    i ∈ ruler X m ↔ i ∈ X := by
  constructor
  · intro hm
    obtain ⟨k,hk,j,_,e⟩ := join_dest hm
    have := (digit_normal X hx).2.2 k hk
    rwa [show i=k by omega]
  · intro hm
    have e := join_mem hm (mem_range.mpr (show 0 < m+1 by omega))
    simpa [ruler] using e

lemma noncongruent (hx : X ∈ digits) (hz : Z ∈ digits) (diff : X ≠ Z) (m : ℕ) :
    ¬ Congruent (ruler X m) (ruler Z m) (span m) := by
  rintro (same|rev)
  · apply diff
    ext i
    by_cases hi : i ≤ 13
    · have h := same i (by unfold span; omega)
      simp only [mark,low_digit hx m i hi,low_digit hz m i hi] at h
      split_ifs at h <;> first | omega | simp_all
    · exact iff_of_false (fun e => hi ((digit_normal _ hx).2.2 i e))
        (fun e => hi ((digit_normal _ hz).2.2 i e))
  · have hm : 1 ∈ ruler X m := (low_digit hx m 1 (by decide)).mpr (digit_special X hx).2.1
    have nm : span m - 1 ∉ ruler Z m := by
      intro mem
      obtain ⟨i,hi,j,_,eq⟩ := join_dest mem
      have := (digit_normal _ hz).2.2 i hi
      unfold span at eq
      exact (digit_special Z hz).2.2 (by rwa [← show i = 12 by omega])
    specialize rev 1 (by unfold span; omega)
    simp [mark,hm,nm] at rev

theorem graphs (hx : X ∈ digits) (hz : Z ∈ digits) (m h : ℕ) (hh : h ≤ span m) :
    Iso (ruler X m) (ruler Z m) h := by
  unfold span at hh
  unfold ruler
  obtain ⟨u,v,q,hu,hv,e,hq,eq⟩ := digit_split hh
  obtain ⟨f,p,fx,pz,ef⟩ := digit_iso hx hz (u+v) (by omega)
  obtain ⟨g,r,gy,rw',eg⟩ := reflIso (range (m+1)) q
  refine ⟨liftMap f g,liftMap p r,packed hx hz fx gy,packed hz hx pz rw',?_⟩
  intro a ha b hb
  obtain ⟨i,hi,j,hj,rfl⟩ := join_dest ha
  obtain ⟨k,hk,l,hl,rfl⟩ := join_dest hb
  have bi := (digit_normal _ hx).2.2 i hi
  have bk := (digit_normal _ hx).2.2 k hk
  have ci := (digit_normal _ hz).2.2 _ (fx i hi).1
  have ck := (digit_normal _ hz).2.2 _ (fx k hk).1
  rw [lift_eval f g i j bi,lift_eval f g k l bk,
      eq_digits bi bk hu hv eq,eq_digits ci ck hu hv eq,eg j hj l hl]
  have e1 := ef i hi k hk
  have e2 := ef k hk i hi
  omega


theorem undirected (hx : X ∈ digits) (hz : Z ∈ digits) (m h : ℕ) (hh : h ≤ span m) :
    ∃ f g : ℕ → ℕ, (∀ i ∈ ruler X m, f i ∈ ruler Z m ∧ g (f i) = i) ∧
      (∀ j ∈ ruler Z m, g j ∈ ruler X m ∧ f (g j) = j) ∧
      ∀ i ∈ ruler X m, ∀ j ∈ ruler X m, Nine.Edge h i j ↔ Nine.Edge h (f i) (f j) := by
  obtain ⟨f,g,fs,gt,e⟩ := graphs hx hz m h hh
  refine ⟨f,g,fs,gt,?_⟩
  intro i hi j hj
  unfold Nine.Edge
  rw [e i hi j hj,e j hj i hi]

theorem homo (hx : X ∈ digits) (hz : Z ∈ digits) (m : ℕ) :
    Homo (ruler X m) (ruler Z m) (span m) := by
  intro h hh
  obtain ⟨f,g,m',l,e⟩ := graphs hx hz m h hh
  rw [pairs (bound hx m),pairs (bound hz m),← transport m' l]
  apply sum_congr rfl
  intro i hi
  rw [← transport m' l]
  apply sum_congr rfl
  intro j hj
  simp only [e i hi j hj]

/-- A form of the two-lag obstruction that only requires per-distance isomorphisms. -/
theorem obstruction (ns : Normal S d) (nt : Normal T d) (iso : ∀ h ≤ d, Iso S T h)
    (t : ℕ → ℝ) (u v : ℕ)
    (support : ∀ i ≤ d, t i ≠ 0 → i=u ∨ i=v) (pd : PD S t) :
    ¬ Neg T t := by
  have id0 := support 0 (by omega) (ne_of_gt (positive_diagonal ns.1 pd))
  let h := min (u+v) (d)
  have hsupport : ∀ i ≤ d, t i ≠ 0 → i=0 ∨ i=h := by
    intro i hi ti
    have := support i hi ti
    unfold h
    omega
  obtain ⟨f,g,m,l,e⟩ := iso h (min_le_right _ _)
  have et : ∀ i ∈ S, ∀ j ∈ S, t (dist i j) = t (dist (f i) (f j)) := by
    intro i hi j hj
    have bi := ns.2.2 i hi
    have bj := ns.2.2 j hj
    have ci := nt.2.2 _ (m i hi).1
    have cj := nt.2.2 _ (m j hj).1
    have e1 := e i hi j hj
    have e2 := e j hj i hi
    have inj : f i = f j → i=j := fun h' => by
      have he := congrArg g h'
      rwa [(m i hi).2,(m j hj).2] at he
    unfold dist
    by_cases he : i=j
    · rw [he]
      simp
    by_cases hd : (i-j)+(j-i) = h
    · rw [hd,show (f i-f j)+(f j-f i)=h by omega]
    have z : t (i-j+(j-i)) = 0 := by
      by_contra hn
      have := hsupport (i-j+(j-i)) (by omega) hn
      omega
    have z' : t (f i-f j+(f j-f i)) = 0 := by
      by_contra hn
      have := hsupport (f i-f j+(f j-f i)) (by omega) hn
      omega
    rw [z,z']
  rintro ⟨y,hy⟩
  have eq : Q S t (y ∘ f) = Q T t y := by
    unfold Q
    rw [← transport m l]
    apply sum_congr rfl
    intro i hi
    rw [← transport m l]
    apply sum_congr rfl
    intro j hj
    simp only [Function.comp_apply,et i hi j hj]
  rw [← eq] at hy
  by_cases pos : ∃ i ∈ S, (y ∘ f) i ≠ 0
  · exact (not_lt_of_ge (pd _ pos).le) hy
  have zero : Q S t (y ∘ f) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hz : (y ∘ f) i = 0 := by
      by_contra nz
      exact pos ⟨i,hi,nz⟩
    simp only [hz,mul_zero,zero_mul,sum_const_zero]
  rw [zero] at hy
  exact lt_irrefl _ hy


def Sharp (S T : R) (d : ℕ) :=
  (∃ (t : ℕ → ℝ) (h : ℕ), d ≤ 2*h ∧ h < d ∧
    (∀ l, t l ≠ 0 ↔ l = 0 ∨ l = h ∨ l = d) ∧ PD S t ∧ Neg T t) ∧
  (∀ (t : ℕ → ℝ) (u v : ℕ), (∀ i ≤ d, t i ≠ 0 → i=u ∨ i=v) → PD S t → ¬ Neg T t)

theorem sharp (hx : X ∈ digits) (hz : Z ∈ digits) (diff : X ≠ Z) (m : ℕ) :
    Sharp (ruler X m) (ruler Z m) (span m) := by
  obtain ⟨_,_,_,gp,lower,_⟩ := sharp_constant
  have n1 := bound hx m
  have n2 := bound hz m
  have sep := lower _ _ _ n1 n2 (homo hx hz m) (noncongruent hx hz diff m)
  exact ⟨separation_to_Q n1 n2 sep.1 gp,obstruction n1 n2 (graphs hx hz m)⟩

theorem pair (m : ℕ) :
    let S := ruler Nine.A m
    let T := ruler Nine.B m
    let d := span m
    Normal S d ∧ Normal T d ∧ Complete S d ∧ Complete T d ∧
    S.card = 9*(m+1) ∧ T.card = 9*(m+1) ∧
    ¬ Congruent S T d ∧ Homo S T d ∧ (∀ h ≤ d, Iso S T h) ∧ Sharp S T d ∧ Sharp T S d := by
  have ha : Nine.A ∈ digits := by decide +kernel
  have hb : Nine.B ∈ digits := by decide +kernel
  have diff : Nine.A ≠ Nine.B := by decide +kernel
  exact ⟨bound ha m,bound hb m,complete ha m,complete hb m,size ha m,size hb m,
    noncongruent ha hb diff m,homo ha hb m,graphs ha hb m,
    sharp ha hb diff m,sharp hb ha diff.symm m⟩

#print axioms pair
#print axioms undirected
#print axioms obstruction

/-- The exact fraction among all available sites, including both endpoints. -/
noncomputable def fraction (X : R) (m : ℕ) : ℝ :=
  ((ruler X m).card : ℝ) / ((span m : ℝ) + 1)

lemma fraction_eq (hx : X ∈ digits) (m : ℕ) :
    fraction X m = (9*((m:ℝ)+1)) / (27*(m:ℝ)+14) := by
  unfold fraction span
  rw [size hx]
  push_cast
  ring

theorem density_excess (hx : X ∈ digits) (m : ℕ) :
    fraction X m - 1/3 = 13 / (3*(27*(m:ℝ)+14)) := by
  have nm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have pos : 0 < 27*(m:ℝ)+14 := by linarith
  rw [fraction_eq hx m,eq_div_iff (by linarith : (3*(27*(m:ℝ)+14) : ℝ) ≠ 0)]
  have eq := div_mul_cancel₀ (9*((m:ℝ)+1)) pos.ne'
  linarith only [eq]

theorem density_positive (hx : X ∈ digits) (m : ℕ) : 1/3 < fraction X m := by
  have nm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  apply sub_pos.mp
  rw [density_excess hx m]
  exact div_pos (by norm_num) (by linarith)

/-- Epsilon-N convergence of both marked fractions to exactly one third.
The same threshold works for either choice of digit set. -/
theorem density_limit : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ X ∈ digits,
    |fraction X m - 1/3| < ε := by
  intro ε ep
  obtain ⟨N,hN⟩ := exists_nat_gt (13 / ε)
  refine ⟨N,?_⟩
  intro m hm X hx
  rw [abs_of_pos (sub_pos.mpr (density_positive hx m)),density_excess hx m]
  have nm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have cmp : (N:ℝ) ≤ m := Nat.cast_le.mpr hm
  have gap : 13 / ε < 3*(27*(m:ℝ)+14) := by linarith
  exact (div_lt_iff₀ (by linarith : 0 < 3*(27*(m:ℝ)+14))).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ ep).mp gap)

theorem dense_examples :
    (∀ m : ℕ, let S := ruler Nine.A m
              let T := ruler Nine.B m
              let d := span m
              Normal S d ∧ Normal T d ∧ Complete S d ∧ Complete T d ∧
              S.card = 9*(m+1) ∧ T.card = 9*(m+1) ∧
              ¬ Congruent S T d ∧ Homo S T d ∧ (∀ h ≤ d, Iso S T h) ∧
              Sharp S T d ∧ Sharp T S d) ∧
    (∀ m, 1/3 < fraction Nine.A m ∧ 1/3 < fraction Nine.B m) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      |fraction Nine.A m - 1/3| < ε ∧ |fraction Nine.B m - 1/3| < ε) := by
  have ha : Nine.A ∈ digits := by decide +kernel
  have hb : Nine.B ∈ digits := by decide +kernel
  refine ⟨pair,fun m => ⟨density_positive ha m,density_positive hb m⟩,?_⟩
  intro ε ep
  obtain ⟨N,lim⟩ := density_limit ε ep
  exact ⟨N,fun m hm => ⟨lim m hm _ ha,lim m hm _ hb⟩⟩

#print axioms density_excess
#print axioms density_limit
#print axioms dense_examples
end ThreeLag.Families.Dense

