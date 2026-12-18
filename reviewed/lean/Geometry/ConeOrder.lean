import PairCounts
open Finset
noncomputable section
namespace ThreeLag.Families
variable {S T : R} {d e h : ℕ}

def barrier (p : ℝ) (l : ℕ) : ℝ := (if l=0 then 2*p else 0) - 2
def spread (S : R) (x : ℕ → ℝ) := ∑ i ∈ S, ∑ j ∈ S, (x i - x j)^2

lemma barrier_eq (S : R) (x : ℕ → ℝ) :
    Q S (barrier S.card) x = spread S x := by
  have diag (i j : ℕ) : (if dist i j=0 then 2*(S.card:ℝ) else 0) * x i * x j =
      if j = i then 2*S.card * (x i)^2 else 0 := by
    unfold dist
    split_ifs <;> first | omega | ring1 | (subst j;ring)
  have row (i : ℕ) (hi : i ∈ S) :
      (∑ j ∈ S, if j=i then 2*(S.card:ℝ)*(x i)^2 else 0) = 2*S.card*(x i)^2 := by simp [hi]
  have red (i j : ℕ) : (x i - x j)^2 = (x i)^2 + (x j)^2 - 2*x i*x j := by ring
  simp only [Q,barrier,sub_mul,diag,sum_sub_distrib,spread,red,sum_add_distrib,
    sum_const,nsmul_eq_mul]
  rw [sum_congr rfl row,←mul_sum,←mul_sum]
  ring

lemma scalar (a L x y z : ℝ) (ha : a^2+1 ≤ L) :
    (a-1)*z^2 ≤ a*x*y + L*((x-z)^2+(y-z)^2) := by
  have b := mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg (x-z)) (sq_nonneg (y-z)))
  linarith only [b, sq_nonneg (z+a*(x-z)),sq_nonneg (z+a*(y-z)),
    sq_nonneg (a*(x-z)+(y-z)),sq_nonneg (x-z),sq_nonneg (y-z),
    sq_nonneg (a*(y-z))]


def adjust (p L : ℝ) (t : ℕ → ℝ) (l : ℕ) := t l + (2*p*L)*barrier p l

lemma adjust_eq (S : R) (L : ℝ) (t x : ℕ → ℝ) :
    Q S (adjust S.card L t) x = Q S t x + 2*S.card*L * spread S x := by
  rw [←barrier_eq]
  simp only [Q,adjust,add_mul,sum_add_distrib,mul_sum,mul_assoc]

lemma constant_sum (S : R) (t : ℕ → ℝ) (z : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (t (dist i j)-1)*z^2) =
      (Q S t (fun _ => 1)-(S.card:ℝ)^2)*z^2 := by
  simp only [Q,mul_one,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem adjusted_PD (S : R) (t : ℕ → ℝ) (L : ℝ)
    (b : ∀ l, (t l)^2 + 1 ≤ L) (gap : (S.card:ℝ)^2 < Q S t (fun _ => 1)) :
    PD S (adjust S.card L t) := by
  intro x hx
  obtain ⟨k,hk,xk⟩ := hx
  have pos := mul_pos (sub_pos.mpr gap) (sq_pos_of_ne_zero xk)
  have s := sum_le_sum (s:=S) (fun i _ => sum_le_sum (s:=S) (fun j _ =>
    scalar (t (dist i j)) L (x i) (x j) (x k) (b _)))
  rw [constant_sum] at s
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at s
  have a : ∑ i ∈ S, (x i-x k)^2 ≤ spread S x := by
    exact sum_le_sum fun i _ => single_le_sum (f:=fun j => (x i-x j)^2)
      (fun j _ => sq_nonneg _) hk
  have p : 0 ≤ (S.card:ℝ)*L :=
    mul_nonneg (by positivity) (by linarith [b 0,sq_nonneg (t 0)])
  rw [adjust_eq]
  unfold Q at pos s ⊢
  simp only [mul_one] at pos s
  linarith only [pos,s,mul_le_mul_of_nonneg_left a p]

def tilt (z b : ℝ) (h l : ℕ) := z + if l=h then b else 0

lemma measure_tilt (ns : Normal S d) (hp : 0 < h) (z b : ℝ) :
    Q S (tilt z b h) (fun _ => 1) = S.card^2*z + 2*b*count S d h := by
  have e (i j : ℕ) : (if dist i j=h then b else 0) =
      b * ((if i+h=j then (1:ℝ) else 0) + (if j+h=i then 1 else 0)) := by
    unfold dist
    split_ifs <;> first | omega | ring1
  have r : (∑ i ∈ S, ∑ j ∈ S, if i+h=j then (1:ℝ) else 0) = count S d h := by
    rw [pairs ns]; push_cast; rfl
  have w : (∑ i ∈ S, ∑ j ∈ S, if j+h=i then (1:ℝ) else 0) = count S d h := by
    rw [sum_comm]; exact r
  simp only [Q,tilt,mul_one,e,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,r,w]
  ring



theorem unequal (ns : Normal S d) (nt : Normal T e) (nc : S.card = T.card)
    (hp : 0 < h) (ne : count S d h ≠ count T e h) :
    ∃ t, PD S t ∧ Neg T t := by
  let p : ℝ := S.card
  let u : ℝ := count S d h
  let v : ℝ := count T e h
  let z := 1 - 2*(u-v)*u
  let b := p^2 * (u-v)
  let L := z^2+(z+b)^2+1

  have pos : 0 < p := by
    have hp' := Finset.card_pos.mpr (show S.Nonempty from ⟨0,ns.1⟩)
    unfold p; exact_mod_cast hp'
  have diff : (1:ℝ) ≤ (u-v)^2 := by
    have f : (1:ℤ) ≤ (count S d h - count T e h)^2 := by
      have r : count S d h - count T e h ≠ 0 := sub_ne_zero.mpr ne
      have := sq_pos_of_ne_zero r
      omega
    unfold u v; exact_mod_cast f
  let t' := tilt (2*z) (2*b) h
  refine ⟨adjust S.card (4*L) t',adjusted_PD _ _ _ ?_ ?_,fun _ => 1,?_⟩
  · intro l
    unfold t' tilt L
    split <;> nlinarith [sq_nonneg z,sq_nonneg (z+b)]
  · rw [measure_tilt ns hp]
    change p^2 < p^2 * (2*z) + 2*(2*b)*u
    unfold z b
    nlinarith [sq_pos_of_ne_zero pos.ne']
  · rw [nc,adjust_eq,measure_tilt nt hp,←nc]
    have zz : spread T (fun _ => 1) = 0 := by simp [spread]
    rw [zz,mul_zero,add_zero]
    change p^2 * (2*z) + 2*(2*b)*v < 0
    unfold z b
    linarith only [mul_le_mul_of_nonneg_left diff (sq_nonneg p),sq_pos_of_ne_zero pos.ne']

lemma at_end (ns : Normal S d) : count S d d = 1 := by
  simp [count,mark,ns.1,ns.2.1]

lemma after_end (ns : Normal S d) (lt : d < h) : count S d h = 0 := by
  have hh : h ∉ S := fun hz => (not_le_of_gt lt) (ns.2.2 h hz)
  simp [count,show d-h=0 by omega,mark,hh]

/-- Even the inclusion from strictly positive tests to semidefinite tests
forces equal diameter and congruence, for normalized sets of equal size. -/
theorem cone_order (ns : Normal S d) (nt : Normal T e) (nc : S.card = T.card)
    (inc : ∀ t, PD S t → ∀ x, 0 ≤ Q T t x) : d=e ∧ Congruent S T d := by
  have same (h : ℕ) (hp : 0 < h) : count S d h = count T e h := by
    by_contra ne
    obtain ⟨t,p,x,b⟩ := unequal ns nt nc hp ne
    exact (not_lt_of_ge (inc t p x)) b
  have eq : d=e := by
    rcases lt_trichotomy d e with dl|de|el
    · have z := same e (by omega)
      rw [at_end nt,after_end ns dl] at z
      omega
    · exact de
    · have z := same d (by omega)
      rw [at_end ns,after_end nt el] at z
      omega
  subst e
  refine ⟨rfl,?_⟩
  by_contra ncong
  have hm : Homo S T d := by
    intro h _
    rcases Nat.eq_zero_or_pos h with he|hp
    · subst h
      rw [pairs ns,pairs nt]
      simp [nc]
    exact same h hp
  obtain ⟨_,_,_,gp,sharp,_⟩ := sharp_constant
  obtain ⟨t,_,_,_,_,p,x,b⟩ := separation_to_Q ns nt (sharp S T d ns nt hm ncong).1 gp
  exact (not_lt_of_ge (inc t p x)) b

#print axioms adjusted_PD
#print axioms unequal
#print axioms cone_order
end ThreeLag.Families


