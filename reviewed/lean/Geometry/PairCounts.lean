import Families
import Roots

open Finset
namespace ThreeLag.Families
variable {S T : R} {n d h : ℕ}

lemma shift_sum {α : Type} [Ring α] (ns : Normal S d) (x : ℕ → α)
    (hx : ∀ i, i ∉ S → x i = 0) (h : ℕ) :
    (∑ i ∈ S, ∑ j ∈ S, if i+h=j then x i*x j else 0) =
    ∑ i ∈ range (d-h+1), x i*x (i+h) := by
  have eq : ∀ i, (∑ j ∈ S, if i+h=j then x i*x j else 0) = x i*x (i+h) := by
    intro i
    rw [sum_ite_eq]
    split_ifs with m
    · rfl
    · rw [hx _ m,mul_zero]
  simp only [eq]
  have sub : S ⊆ range (d+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (ns.2.2 i hi))
  have sub' : range (d-h+1) ⊆ range (d+1) := by
    intro i hi
    rw [mem_range] at hi ⊢
    omega
  rw [sum_subset sub (fun i _ ni => by rw [hx _ ni, zero_mul]),
    sum_subset sub' (fun i _ ni => ?_)]
  have m : i+h ∉ S := by
    intro m
    have := ns.2.2 _ m
    rw [mem_range] at ni
    omega
  rw [hx _ m,mul_zero]

lemma pairs (ns : Normal S d) (h : ℕ) :
    count S d h = ∑ i ∈ S, ∑ j ∈ S, if i+h=j then (1:ℤ) else 0 := by
  unfold count
  rw [← shift_sum ns (mark S) (fun i ni => by simp [mark,ni])]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [mark,if_pos hi,if_pos hj,one_mul]

lemma transport {f g : ℕ → ℕ} (m : ∀ i ∈ S, f i ∈ T ∧ g (f i) = i)
    (l : ∀ i ∈ T, g i ∈ S ∧ f (g i) = i) {α : Type} [AddCommMonoid α] (y : ℕ → α) :
    (∑ i ∈ S, y (f i)) = ∑ i ∈ T, y i :=
  sum_nbij' f g (fun _ hi => (m _ hi).1) (fun _ hi => (l _ hi).1)
    (fun _ hi => (m _ hi).2) (fun _ hi => (l _ hi).2) (fun _ _ => rfl)

theorem homometric (hs : S ∈ family n) (ht : T ∈ family n) : Homo S T (D n) := by
  intro h hh
  obtain ⟨f,g,m,l,e⟩ := graphs hs ht h hh
  rw [pairs (normal hs),pairs (normal ht),← transport m l]
  apply sum_congr rfl
  intro i hi
  rw [← transport m l]
  apply sum_congr rfl
  intro j hj
  simp only [e i hi j hj]

noncomputable section
def dist (i j : ℕ) := (i-j)+(j-i)
def Q (S : R) (t : ℕ → ℝ) (x : ℕ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, t (dist i j) * x i * x j
def PD (S : R) (t : ℕ → ℝ) := ∀ x, (∃ i ∈ S, x i ≠ 0) → 0 < Q S t x
def Neg (S : R) (t : ℕ → ℝ) := ∃ y, Q S t y < 0

def kernel (d h : ℕ) (a b : ℝ) (l : ℕ) : ℝ :=
  (if l = 0 then 1 else 0) - (if l = d then a else 0) - (if l = h then b else 0)

def shift (i j h : ℕ) (x : ℕ → ℝ) := if i+h=j then x i * x j else 0

lemma splitEntry (i j h : ℕ) (hp : 0 < h) (a : ℝ) (x : ℕ → ℝ) :
    (if dist i j = h then a else 0) * x i * x j =
      a * (shift i j h x + shift j i h x) := by
  unfold dist shift
  split_ifs <;> first | omega | ring

lemma shifted (ns : Normal S d) (h : ℕ) (hp : 0 < h) (a : ℝ)
    (x : ℕ → ℝ) (hx : OnRuler S x) :
    (∑ i ∈ S, ∑ j ∈ S, (if dist i j = h then a else 0) * x i * x j) =
      2*a*lagSum d h x := by
  have eq : (∑ i ∈ S, ∑ j ∈ S, shift i j h x) = lagSum d h x :=
    shift_sum ns x hx h
  have eq' : (∑ i ∈ S, ∑ j ∈ S, shift j i h x) = lagSum d h x := by
    rw [sum_comm]
    exact eq
  simp only [splitEntry _ _ _ hp,← mul_sum,sum_add_distrib,eq,eq']
  ring

lemma diagonal (ns : Normal S d) (x : ℕ → ℝ) (hx : OnRuler S x) :
    (∑ i ∈ S, ∑ j ∈ S, (if dist i j = 0 then (1 : ℝ) else 0) * x i * x j) =
      energy d x := by
  have eq : ∀ i j, (if dist i j = 0 then (1 : ℝ) else 0) * x i * x j =
      if i+0=j then x i * x j else 0 := by
    intro i j
    unfold dist
    split_ifs <;> first | omega | ring
  simp only [eq]
  rw [shift_sum ns x hx]
  simp only [Nat.sub_zero,add_zero,energy,sq]

lemma compressed (ns : Normal S d) (hh : h < d) (hp : 0 < h)
    (a b : ℝ) (x : ℕ → ℝ) (hx : OnRuler S x) :
    Q S (kernel d h a b) x = form d h a b x := by
  have ed : lagSum d d x = x 0*x d := by simp [lagSum]
  unfold Q kernel
  simp only [sub_mul,sum_sub_distrib]
  rw [diagonal ns x hx,shifted ns d (by omega) a x hx,shifted ns h hp b x hx,ed]
  unfold form
  ring

theorem separation_to_Q {g : ℝ} (ns : Normal S d) (nt : Normal T d)
    (sep : Separates S T d g) (gp : 0 < g) :
    ∃ (t : ℕ → ℝ) (h : ℕ), d ≤ 2*h ∧ h < d ∧
      (∀ l, t l ≠ 0 ↔ l = 0 ∨ l = h ∨ l = d) ∧ PD S t ∧ Neg T t := by
  obtain ⟨h,a,b,h2,hh,ap,_,bp,_,good,y,hy,ey,fy⟩ := sep
  have hp : 0 < h := by omega
  refine ⟨kernel d h a b,h,h2,hh,?_,?_,y,?_⟩
  · intro l
    unfold kernel
    split_ifs <;> first | omega | simp_all <;> first | omega | linarith
  · intro x hx
    let z : ℕ → ℝ := fun i => if i ∈ S then x i else 0
    have hz : OnRuler S z := fun _ m => if_neg m
    have ep : 0 < energy d z := by
      obtain ⟨i,hi,xi⟩ := hx
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_range.mpr
        (Nat.lt_succ_of_le (ns.2.2 i hi)),sq_pos_of_ne_zero (by simpa [z,hi])⟩
    have eq : Q S (kernel d h a b) x = Q S (kernel d h a b) z := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp [z,hi,hj]
    rw [eq,compressed ns hh hp a b z hz]
    exact lt_of_lt_of_le (mul_pos gp ep) (good z hz)
  · rw [compressed nt hh hp a b y hy]
    exact lt_of_le_of_lt fy (mul_neg_of_neg_of_pos (neg_lt_zero.mpr gp) ey)

lemma positive_diagonal {t : ℕ → ℝ} (h0 : 0 ∈ S) (pd : PD S t) : 0 < t 0 := by
  let x : ℕ → ℝ := fun i => if i=0 then 1 else 0
  have pos := pd x ⟨0,h0,by simp [x]⟩
  unfold Q at pos
  rw [sum_eq_single_of_mem 0 h0] at pos
  · rw [sum_eq_single_of_mem 0 h0] at pos
    · simpa [x,dist] using pos
    · intro j _ hj
      simp [x,hj]
  · intro i _ hi
    simp [x,hi]

theorem two_impossible (hs : S ∈ family n) (ht : T ∈ family n)
    (t : ℕ → ℝ) (u v : ℕ)
    (support : ∀ i ≤ D n, t i ≠ 0 → i=u ∨ i=v) (pd : PD S t) :
    ¬ Neg T t := by
  have id0 := support 0 (by omega) (ne_of_gt (positive_diagonal (normal hs).1 pd))
  let h := min (u+v) (D n)
  have hsupport : ∀ i ≤ D n, t i ≠ 0 → i=0 ∨ i=h := by
    intro i hi ti
    have := support i hi ti
    unfold h
    omega
  obtain ⟨f,g,m,l,e⟩ := graphs hs ht h (min_le_right _ _)
  have et : ∀ i ∈ S, ∀ j ∈ S, t (dist i j) = t (dist (f i) (f j)) := by
    intro i hi j hj
    have bi := (normal hs).2.2 i hi
    have bj := (normal hs).2.2 j hj
    have ci := (normal ht).2.2 _ (m i hi).1
    have cj := (normal ht).2.2 _ (m j hj).1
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

/-- Family theorem with the same quadratic-form semantics for both tests. -/
theorem large_families (n : ℕ) :
    (family n).card = 2^n ∧ D n = (27^n - 1)/2 ∧
    (∀ S ∈ family n, S.card = 9^n ∧ Normal S (D n) ∧ Complete S (D n)) ∧
    ∀ S ∈ family n, ∀ T ∈ family n,
      (∀ h ≤ D n, Iso S T h) ∧ Homo S T (D n) ∧
      (S ≠ T → ¬Congruent S T (D n) ∧
        (∃ (t : ℕ → ℝ) (h : ℕ), D n ≤ 2*h ∧ h < D n ∧
          (∀ l, t l ≠ 0 ↔ l = 0 ∨ l = h ∨ l = D n) ∧ PD S t ∧ Neg T t) ∧
        (∀ (t : ℕ → ℝ) (u v : ℕ),
          (∀ i ≤ D n, t i ≠ 0 → i=u ∨ i=v) → PD S t → ¬ Neg T t)) := by
  refine ⟨number n,diameter n,fun _ hs => ⟨size hs,normal hs,complete hs⟩,?_⟩
  intro X hx Y hy
  refine ⟨graphs hx hy,homometric hx hy,?_⟩
  intro e
  obtain ⟨_,_,_,gp,sharp,_⟩ := sharp_constant
  exact ⟨distinct hx hy e, separation_to_Q (normal hx) (normal hy)
    (sharp _ _ _ (normal hx) (normal hy) (homometric hx hy) (distinct hx hy e)).1 gp,
    two_impossible hx hy⟩

#print axioms separation_to_Q
#print axioms two_impossible
#print axioms large_families
#print axioms homometric
#print axioms compressed

end
end ThreeLag.Families

