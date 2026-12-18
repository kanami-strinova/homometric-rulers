import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Interval

/- Exact real inequalities for arbitrary run rectangles.
   The weighted quadratic energy is expanded into finite sums. No matrix
   square root or external numerical certificate is required. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Rectangle

def seg (a b : ℤ) : Finset ℤ :=
  (range (b + 1 - a).toNat).image fun i : ℕ => a + (i : ℤ)

@[simp] theorem mem_seg {a b i : ℤ} : i ∈ seg a b ↔ a ≤ i ∧ i ≤ b := by
  simp only [seg, mem_image, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨(i-a).toNat, by omega, by omega⟩

@[simp] theorem card_seg (a b : ℤ) : (seg a b).card = (b + 1 - a).toNat := by
  unfold seg
  rw [card_image_of_injective, card_range]
  intro i j eq
  dsimp at eq
  omega

abbrev run (n : ℤ) := seg 1 n
def G (n i j : ℤ) : ℝ := 2 * ((min i j : ℤ) - (i:ℝ)*j / ((n:ℝ)+1))

theorem Gsym (n i j : ℤ) : G n i j = G n j i := by
  simp [G, min_comm, mul_comm]

theorem Gzero {n i : ℤ} (hi : 0 ≤ i) : G n i 0 = 0 := by
  simp [G, min_eq_right hi]

theorem Gend {n i : ℤ} (hn : 0 ≤ n) (hi : i ≤ n+1) : G n i (n+1) = 0 := by
  have h : (0:ℝ) < n+1 := by exact_mod_cast (show 0 < n+1 by omega)
  simp [G, min_eq_left hi, mul_div_cancel_right₀ _ h.ne']

theorem Gidentity (n i j : ℤ) :
    G n (i-1) (j-1) - G n (i-1) j - (G n i (j-1) - G n i j) =
      (if i = j then 2 else 0) - 2/((n:ℝ)+1) := by
  have mn : min (i-1) (j-1) - min (i-1) j - (min i (j-1) - min i j) =
      (if i = j then 1 else 0 : ℤ) := by split <;> omega
  have m := congrArg (fun t : ℤ => (t:ℝ)) mn
  push_cast at m
  unfold G
  push_cast
  split <;> rename_i eq <;> simp [eq] at m ⊢ <;> ring_nf at m ⊢
  linarith

theorem sbp {n : ℤ} (hn : 0 ≤ n) (z f : ℤ → ℝ) (h0 : f 0 = 0)
    (he : f (n+1) = 0) :
    ∑ i ∈ run n, (z (i+1) - z i)*f i =
    ∑ i ∈ run (n+1), z i * (f (i-1) - f i) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  · have aux : ∑ i ∈ run n, z (i+1) * f i =
        ∑ i ∈ seg 2 (n+1), z i * f (i-1) := by
      apply sum_bij' (fun i _ => i+1) (fun j _ => j-1)
      · intro i hi; simp [run] at hi ⊢
      · intro j hj; simp [run] at hj ⊢
      · intros; simp
      · intro i hi; simp only [run, mem_seg] at hi ⊢; omega
      · intro j hj; simp only [run, mem_seg] at hj ⊢; omega
    rw [aux, show run (n+1) = insert 1 (seg 2 (n+1)) by
      ext i; simp [run]; omega, sum_insert (by simp)]
    simp [h0]
  · rw [show run (n+1) = insert (n+1) (run n) by
      ext i; simp [run]; omega, sum_insert (by simp [run])]
    simp [he]

abbrev Kernel := ℤ → ℤ → ℝ
def H (n i j : ℤ) : ℝ := (if i = j then 2 else 0) - 2/((n:ℝ)+1)
def diff (z : ℤ → ℝ) (i : ℤ) := z (i+1) - z i
def bil (n : ℤ) (K : Kernel) (a b : ℤ → ℝ) :=
  ∑ i ∈ run n, a i * ∑ j ∈ run n, b j * K i j

theorem bil_sbp {n : ℤ} (hn : 0 ≤ n) (a b : ℤ → ℝ) :
    bil n (G n) (diff a) (diff b) = bil (n+1) (H n) a b := by
  unfold bil diff
  rw [sbp hn a (fun i => ∑ j ∈ run n, (b (j+1)-b j) * G n i j)]
  · apply sum_congr rfl
    intro i hi
    simp only [run, mem_seg] at hi
    congr 1
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [sbp hn b (fun j => G n (i-1) j - G n i j)]
    · apply sum_congr rfl
      intro j _
      congr 1
      unfold H
      rw [← Gidentity n i j]
      ring
    · rw [Gzero (by omega), Gzero (by omega), sub_self]
    · rw [Gend hn (by omega), Gend hn (by omega), sub_self]
  · apply sum_eq_zero
    intro j hj
    simp only [run, mem_seg] at hj
    rw [Gsym, Gzero (by omega), mul_zero]
  · apply sum_eq_zero
    intro j hj
    simp only [run, mem_seg] at hj
    rw [Gsym, Gend hn (by omega), mul_zero]

def energy (r s : ℤ) (A B R : Kernel) :=
  ∑ i ∈ run r, ∑ j ∈ run r, A i j * bil s B (R i) (R j)

theorem energy_transpose (r s : ℤ) (A B R : Kernel) :
    energy r s A B R = energy s r B A (fun i j => R j i) := by
  unfold energy bil
  simp_rw [mul_sum]
  -- i,j,x,y -> x,y,i,j
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def stencil (Z : Kernel) (i x : ℤ) :=
  Z (i+1) (x+1) - Z i (x+1) - (Z (i+1) x - Z i x)

theorem energy_sbp {r s : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s) (Z : Kernel) :
    energy r s (G r) (G s) (stencil Z) =
      energy (r+1) (s+1) (H r) (H s) Z := by
  let W : Kernel := fun i x => Z (i+1) x - Z i x
  have e : energy r s (G r) (G s) (stencil Z) =
      energy r (s+1) (G r) (H s) W := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact congrArg (fun y : ℝ => G r i j * y) (bil_sbp hs (W i) (W j))
  rw [e, energy_transpose, energy_transpose (r+1)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact congrArg (fun y : ℝ => H s i j * y)
    (bil_sbp hr (fun t => Z t i) (fun t => Z t j))

def act (r s : ℤ) (A B R : Kernel) (i x : ℤ) : ℝ :=
  ∑ j ∈ run r, (∑ y ∈ run s, R j y * B x y) * A i j

theorem energy_act (r s : ℤ) (A B R : Kernel) :
    energy r s A B R =
      ∑ i ∈ run r, ∑ x ∈ run s, R i x * act r s A B R i x := by
  unfold energy bil act
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  simp_rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem bounded_sum {S T : Finset ℤ} {f : ℤ → ℝ} {c b : ℝ}
    (hc : 0 ≤ c) (hcT : (T.card:ℝ) ≤ b)
    (zero : ∀ i ∈ S, i ∉ T → f i = 0)
    (bound : ∀ i ∈ S, i ∈ T → |f i| ≤ c) : |∑ i ∈ S, f i| ≤ b*c := by
  have eq : ∑ i ∈ S, f i = ∑ i ∈ S ∩ T, f i := by
    symm
    apply sum_subset inter_subset_left
    intro i hi ht
    exact zero i hi (fun h => ht (mem_inter.mpr ⟨hi, h⟩))
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i ∈ S ∩ T, c := by
      apply sum_le_sum
      intro i hi
      exact bound i (mem_inter.mp hi).1 (mem_inter.mp hi).2
    _ = ((S ∩ T).card:ℝ) * c := by simp
    _ ≤ b*c := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hcT) hc

theorem H_bound {n i : ℤ} (hi : i ∈ run (n+1)) (u : ℤ → ℝ) (B : ℝ)
    (hu : ∀ j ∈ run (n+1), |u j| ≤ B) :
    |∑ j ∈ run (n+1), u j * H n i j| ≤ 4 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hu i hi)
  have hn := (mem_seg.mp hi)
  have pos : 0 < (n:ℝ)+1 := by exact_mod_cast (show 0 < n+1 by omega)
  have ct : ((run (n+1)).card:ℝ) = (n:ℝ)+1 := by
    simp only [run, card_seg]
    exact_mod_cast (show ((n+1+1-1).toNat:ℤ)=n+1 by omega)
  have hsum : |∑ j ∈ run (n+1), u j| ≤ ((n:ℝ)+1)*B :=
    bounded_sum hB ct.le (fun _ hi' hi'' => (hi'' hi').elim) (fun t ht _ => hu t ht)
  have h1 : ∑ j ∈ run (n+1), u j * H n i j =
      u i * 2 - (∑ j ∈ run (n+1), u j) * (2/((n:ℝ)+1)) := by
    simp only [H, mul_sub, sum_sub_distrib, sum_mul]
    congr 1
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
  rw [h1]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_pos (div_pos (by norm_num) pos)]
  calc
    _ ≤ B * 2 + (((n:ℝ)+1)*B)*(2/((n:ℝ)+1)) := by
      gcongr
      exact hu i hi
    _ = 4 * B := by field_simp; ring

def len (r s t : ℤ) : ℤ := max 0 (min r (s-t) + 1 - max 1 (1-t))
def rows (r s t : ℤ) := seg (max 1 (1-t)) (min r (s-t))
theorem len_card (r s t : ℤ) : ((rows r s t).card:ℤ) = len r s t := by
  simp only [rows, card_seg, len]
  omega

theorem rows_iff (r s t i : ℤ) :
    i ∈ rows r s t ↔ i ∈ run r ∧ i+t ∈ run s := by
  simp only [rows, run, mem_seg]
  omega

def mass (r s g h j : ℤ) := len r s g + len r s h + len r s j
def active (r s g h j : ℤ) := rows r s g ∪ rows r s h ∪ rows r s j

theorem active_card (r s g h j : ℤ) :
    ((active r s g h j).card : ℤ) ≤ mass r s g h j := by
  unfold active mass
  have h1 := card_union_le (rows r s g ∪ rows r s h) (rows r s j)
  have h2 := card_union_le (rows r s g) (rows r s h)
  simp only [← len_card]
  omega

theorem active_depth {r s g h j i : ℤ} (hrs : r ≤ s)
    (hi : i ∈ active r s g h j) :
    min i (r+1-i) ≤ mass r s g h j := by
  simp only [active, mem_union, rows_iff, run, mem_seg] at hi
  unfold mass len
  omega

def spike (t x : ℤ) : ℝ := if x = t then 1 else 0
def ramp (t x : ℤ) : ℝ := ((max 0 (x-t) : ℤ):ℝ)
def triple (g h j : ℤ) (a : ℝ) (i x : ℤ) :=
  spike h (x-i) - a * spike g (x-i) - (1-a) * spike j (x-i)
def tent (g h j : ℤ) (a : ℝ) (t : ℤ) :=
  a*ramp g t - ramp h t + (1-a)*ramp j t

theorem ramp_diff (t x : ℤ) :
    ramp t (x+1) + ramp t (x-1) = 2 * ramp t x + spike t x := by
  unfold ramp spike
  split
  · exact_mod_cast (by omega : max 0 (x+1-t) + max 0 (x-1-t) = 2 * max 0 (x-t) + 1)
  · exact_mod_cast (by omega : max 0 (x+1-t) + max 0 (x-1-t) = 2 * max 0 (x-t) + 0)
 
theorem stencil_eq (g h j : ℤ) (a : ℝ) :
    stencil (fun i x => tent g h j a (x-i)) = triple g h j a := by
  funext i x
  simp only [stencil, triple, tent, show x+1-(i+1)=x-i by omega,
    show x+1-i=x-i+1 by omega, show x-(i+1)=x-i-1 by omega]
  linarith only [congrArg (fun t : ℝ => a*t) (ramp_diff g (x-i)),
    ramp_diff h (x-i), congrArg (fun t : ℝ => (1-a)*t) (ramp_diff j (x-i))]

theorem tent_shape {g h j : ℤ} {a : ℝ} (gh : g < h) (hj : h < j)
    (ha : a * ((j:ℝ)-g) = (j:ℝ)-h) (t : ℤ) :
    tent g h j a t =
      if t ≤ g then 0 else if t ≤ h then a*((t:ℝ)-g)
      else if t ≤ j then (1-a)*((j:ℝ)-t) else 0 := by
  unfold tent ramp
  split
  · rw [max_eq_left (by omega : t-g ≤ 0), max_eq_left (by omega : t-h ≤ 0),
      max_eq_left (by omega : t-j ≤ 0)]
    simp
  · rw [max_eq_right (by omega : 0 ≤ t-g)]
    split
    · rw [max_eq_left (by omega : t-h ≤ 0), max_eq_left (by omega : t-j ≤ 0)]
      simp
    · rw [max_eq_right (by omega : 0 ≤ t-h)]
      split
      · rw [max_eq_left (by omega : t-j ≤ 0)]
        push_cast
        linarith
      · rw [max_eq_right (by omega : 0 ≤ t-j)]
        push_cast
        linarith

theorem tent_bound {g h j : ℤ} {a : ℝ} (gh : g < h) (hj : h < j)
    (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (ha : a * ((j:ℝ)-g) = (j:ℝ)-h) (t : ℤ) :
    |tent g h j a t| ≤ (j:ℝ)-g := by
  rw [tent_shape gh hj ha]
  have hΔ : (0:ℝ) ≤ (j:ℝ)-g := sub_nonneg.mpr (by exact_mod_cast (show g ≤ j by omega))
  split
  · simpa using hΔ
  split
  · have pos : (g:ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
    have hi : (t:ℝ) ≤ j := by exact_mod_cast (show t ≤ j by omega)
    rw [abs_of_nonneg (mul_nonneg a0 (sub_nonneg.mpr pos))]
    nlinarith
  split
  · have pos : (t:ℝ) ≤ j := by exact_mod_cast (show t ≤ j by omega)
    have hi : (g:ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr pos))]
    nlinarith
  · simpa using hΔ

theorem second_bound {r s g h j : ℤ} {a : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (gh : g < h) (hj : h < j)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (ha : a * ((j:ℝ)-g) = (j:ℝ)-h)
    (hm : j-g ≤ mass r s g h j) :
    |energy r s (G r) (G s) (triple g h j a)| ≤
      48 * (mass r s g h j : ℝ) * ((j:ℝ)-g)^3 := by
  let Z : Kernel := fun i x => tent g h j a (x-i)
  let d : ℝ := (j:ℝ)-g
  let m : ℝ := (mass r s g h j : ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast (show g ≤ j by omega))
  have bz : ∀ i x, |Z i x| ≤ d := fun i x => tent_bound gh hj a0 a1 ha (x-i)
  have zz (i x : ℤ) (ht : ¬ (g < x-i ∧ x-i ≤ j)) : Z i x = 0 := by
    dsimp [Z]
    rw [tent_shape gh hj ha]
    split_ifs <;> first | rfl | omega
  have proj (i x : ℤ) (hi : i ∈ run (r+1)) (hx : x ∈ run (s+1)) :
      |act (r+1) (s+1) (H r) (H s) Z i x| ≤ 4 * (4 * d) := by
    apply H_bound hi
    intro u _
    exact H_bound hx (Z u) d (fun t _ => bz u t)
  let T := seg (max 1 (1-j)) (min (r+1) (s+1-g))
  have cT : (T.card:ℝ) ≤ 3*m := by
    have hc : (T.card:ℤ) ≤ 3*mass r s g h j := by
      dsimp [T]
      rw [card_seg]
      unfold mass len at hm ⊢
      omega
    dsimp [m]
    exact_mod_cast hc
  rw [← stencil_eq g h j a, energy_sbp hr hs, energy_act]
  change |∑ i ∈ run (r+1), ∑ x ∈ run (s+1), Z i x *
    act (r+1) (s+1) (H r) (H s) Z i x| ≤ 48 * m * d^3
  rw [show 48 * m * d^3 = 3*m * (d*(d*(4*(4*d)))) by ring]
  apply bounded_sum (by positivity) cT
  · intro i hi ht
    apply sum_eq_zero
    intro x hx
    have hz : ¬ (g < x-i ∧ x-i ≤ j) := by
      simp only [run, T, mem_seg] at hi hx ht
      omega
    rw [zz i x hz, zero_mul]
  · intro i hi _
    have c : ((seg (i+g+1) (i+j)).card:ℝ) ≤ d := by
      dsimp [d]
      rw [card_seg]
      exact_mod_cast (show (((i+j+1-(i+g+1)).toNat):ℤ) ≤ j-g by omega)
    apply bounded_sum (by positivity) c
    · intro x _ hx
      have hz : ¬ (g < x-i ∧ x-i ≤ j) := by rw [mem_seg] at hx; omega
      rw [zz i x hz, zero_mul]
    · intro x hx _
      rw [abs_mul]
      exact mul_le_mul (bz i x) (proj i x hi hx) (abs_nonneg _) hd


theorem mass_nonneg (r s g h j : ℤ) : 0 ≤ mass r s g h j := by
  unfold mass len
  omega

theorem G_formula {n i : ℤ} (hi : i ∈ run n) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*((n:ℝ)+1) = (i:ℝ) ∧
      ∀ j : ℤ, G n i j = 2 * ((min i j : ℤ) - t*j) := by
  have hv := mem_seg.mp hi
  have hn : 0 < (n:ℝ)+1 := by exact_mod_cast (show 0 < n+1 by omega)
  refine ⟨(i:ℝ)/((n:ℝ)+1), div_nonneg ?_ hn.le, (div_le_one hn).mpr ?_,
    div_mul_cancel₀ _ hn.ne', ?_⟩
  · exact_mod_cast (show 0 ≤ i by omega)
  · exact_mod_cast (show i ≤ n+1 by omega)
  · intro j; unfold G; ring

theorem G_depth {n i j : ℤ} (hi : i ∈ run n) (hj : j ∈ run n) :
    |G n i j| ≤ 2 * ((min i (n+1-i) : ℤ):ℝ) := by
  have hx := mem_seg.mp hi
  obtain ⟨t,t0,t1,te,tf⟩ := G_formula hj
  rw [Gsym, tf]
  have i0 : (0:ℝ) ≤ i := by exact_mod_cast (show 0 ≤ i by omega)
  have in' : (0:ℝ) ≤ (n:ℝ)+1-i :=
    sub_nonneg.mpr (by exact_mod_cast (show i ≤ n+1 by omega))
  have h1 : 0 ≤ t*i := mul_nonneg t0 i0
  have h2 : t*i ≤ (i:ℝ) := by nlinarith
  have h3 : 0 ≤ t*((n:ℝ)+1-i) := mul_nonneg t0 in'
  have h4 : t*((n:ℝ)+1-i) ≤ (n:ℝ)+1-i := by nlinarith
  have lo : t*i ≤ (min j i : ℤ) := by
    rw [Int.cast_min]
    exact le_min (by linarith) h2
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr lo))]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_min ?_ ?_
  · linarith [min_le_right (j:ℝ) (i:ℝ)]
  · linarith [min_le_left (j:ℝ) (i:ℝ)]

def clip (n t : ℤ) := max 0 (min (n+1) t)

theorem G_clip_lip {n i : ℤ} (hi : i ∈ run n) {y z : ℤ} (hyz : y ≤ z) :
    |G n i (clip n z) - G n i (clip n y)| ≤ 2 * ((z:ℝ)-y) := by
  obtain ⟨t,t0,t1,_,tf⟩ := G_formula hi
  have b1 : (0:ℝ) ≤ (clip n z:ℝ) - clip n y :=
    sub_nonneg.mpr (by exact_mod_cast (show clip n y ≤ clip n z by unfold clip; omega))
  have b2 : (clip n z:ℝ) - clip n y ≤ (z:ℝ) - y := by
    exact_mod_cast (show clip n z - clip n y ≤ z-y by unfold clip; omega)
  have b3 : (0:ℝ) ≤ ((min i (clip n z):ℤ):ℝ) - (min i (clip n y):ℤ) :=
    sub_nonneg.mpr (by exact_mod_cast
      (show min i (clip n y) ≤ min i (clip n z) by unfold clip; omega))
  have b4 : ((min i (clip n z):ℤ):ℝ) - (min i (clip n y):ℤ) ≤ (z:ℝ) - y := by
    exact_mod_cast (show min i (clip n z) - min i (clip n y) ≤ z-y by unfold clip; omega)
  rw [tf, tf, abs_sub_le_iff]
  constructor
  · linarith [mul_nonneg t0 b1]
  · linarith [mul_nonneg (sub_nonneg.mpr t1) b1]

theorem spike_G {n x : ℤ} (hx : x ∈ run n) (i t : ℤ) :
    ∑ y ∈ run n, spike t (y-i)*G n x y = G n x (clip n (i+t)) := by
  have ha := mem_seg.mp hx
  simp only [spike, show ∀ y : ℤ, y-i=t ↔ y=i+t from fun y => by omega,
    ite_mul, one_mul, zero_mul, sum_ite_eq', run, mem_seg]
  split
  · rw [show clip n (i+t)=i+t by unfold clip; omega]
  · by_cases h : i+t ≤ 0
    · rw [show clip n (i+t)=0 by unfold clip; omega, Gzero (by omega)]
    · rw [show clip n (i+t)=n+1 by unfold clip; omega, Gend (by omega) (by omega)]

theorem row_bound {n x g h j : ℤ} {a : ℝ} (hx : x ∈ run n) (gh : g < h) (hj : h < j)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (i : ℤ) :
    |∑ y ∈ run n, triple g h j a i y * G n x y| ≤ 2*((j:ℝ)-g) := by
  simp only [triple, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, spike_G hx]
  let f := fun t => G n x (clip n (i+t))
  have h1 : |f h - f g| ≤ 2*((j:ℝ)-g) := by
    apply (G_clip_lip hx (show i+g ≤ i+h by omega)).trans
    push_cast
    linarith [show (h:ℝ) ≤ j by exact_mod_cast hj.le]
  have h2 : |f h - f j| ≤ 2*((j:ℝ)-g) := by
    rw [abs_sub_comm]
    apply (G_clip_lip hx (show i+h ≤ i+j by omega)).trans
    push_cast
    linarith [show (g:ℝ) ≤ h by exact_mod_cast gh.le]
  rw [← sub_mul 1 a]
  change |f h - a*f g - (1-a)*f j| ≤ _
  rw [show f h - a*f g - (1-a)*f j = a*(f h-f g) + (1-a)*(f h-f j) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg (sub_nonneg.mpr a1)]
  linarith [mul_le_mul_of_nonneg_left h1 a0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr a1)]

theorem outside_active {r s g h j i x : ℤ} (a : ℝ) (hi : i ∈ run r) (hx : x ∈ run s)
    (ht : i ∉ active r s g h j) : triple g h j a i x = 0 := by
  simp only [active, mem_union, rows_iff, run, mem_seg] at ht
  simp only [run, mem_seg] at hi hx
  simp [triple, spike, show x-i ≠ g by omega, show x-i ≠ h by omega, show x-i ≠ j by omega]

theorem triple_bound {g h j : ℤ} {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (i x : ℤ) :
    |triple g h j a i x| ≤ 3 := by
  unfold triple spike
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem first_bound {r s g h j : ℤ} {a : ℝ} (hrs : r ≤ s) (gh : g < h) (hj : h < j)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    |energy r s (G r) (G s) (triple g h j a)| ≤
      48 * (mass r s g h j : ℝ)^3 * ((j:ℝ)-g) := by
  let R := triple g h j a
  let T := active r s g h j
  let d : ℝ := (j:ℝ)-g
  let m : ℝ := (mass r s g h j : ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast (show g ≤ j by omega))
  have hm : 0 ≤ m := by dsimp [m]; exact_mod_cast mass_nonneg r s g h j
  have ct : (T.card:ℝ) ≤ m := by
    dsimp [T, m]
    exact_mod_cast active_card r s g h j
  have act_bound (i x : ℤ) (hi : i ∈ run r) (hi' : i ∈ T) (hx : x ∈ run s) :
      |act r s (G r) (G s) R i x| ≤ m * (2*d*(2*m)) := by
    apply bounded_sum (by positivity) ct
    · intro u hu hu'
      have z : ∑ y ∈ run s, R u y * G s x y = 0 := by
        apply sum_eq_zero
        intro y hy
        exact mul_eq_zero_of_left (outside_active a hu hy hu') _
      rw [z, zero_mul]
    · intro u hu _
      have eu : |G r i u| ≤ 2*m := by
        apply (G_depth hi hu).trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        dsimp [m]
        exact_mod_cast active_depth hrs hi'
      rw [abs_mul]
      exact mul_le_mul (row_bound hx gh hj a0 a1 u) eu (abs_nonneg _) (by positivity)
  rw [energy_act]
  change |∑ i ∈ run r, ∑ x ∈ run s, R i x * act r s (G r) (G s) R i x| ≤ 48*m^3*d
  calc
    _ ≤ m * (3 * (3 * (m * (2*d*(2*m))))) := by
      apply bounded_sum (by positivity) ct
      · intro i hi hi'
        apply sum_eq_zero
        intro x hx
        exact mul_eq_zero_of_left (outside_active a hi hx hi') _
      · intro i hi hi'
        have c : (({i+g,i+h,i+j} : Finset ℤ).card : ℝ) ≤ 3 := by
          have p : ({i+g,i+h,i+j} : Finset ℤ).card ≤ 3 := by
            simp [show i+g ≠ i+h by omega, show i+g ≠ i+j by omega,
              show i+h ≠ i+j by omega, gh.ne, hj.ne, (lt_trans gh hj).ne]
          exact_mod_cast p
        apply bounded_sum (by positivity) c
        · intro x _ hx
          simp only [mem_insert, mem_singleton] at hx
          simp [R, triple, spike, show x-i ≠ g by omega, show x-i ≠ h by omega,
            show x-i ≠ j by omega]
        · intro x hx _
          rw [abs_mul]
          exact mul_le_mul (triple_bound a0 a1 i x) (act_bound i x hi hi' hx)
            (abs_nonneg _) (by norm_num)
    _ = 36*m^3*d := by ring
    _ ≤ _ := by gcongr; norm_num

theorem triple_transpose (g h j : ℤ) (a : ℝ) :
    (fun i x => triple g h j a x i) = triple (-j) (-h) (-g) (1-a) := by
  funext i x
  simp only [triple, spike, show x-i = -g ↔ i-x=g by omega,
    show x-i = -h ↔ i-x=h by omega, show x-i = -j ↔ i-x=j by omega]
  ring

theorem mass_transpose (r s g h j : ℤ) :
    mass s r (-j) (-h) (-g) = mass r s g h j := by
  have e (t : ℤ) : len s r (-t) = len r s t := by unfold len; omega
  unfold mass
  rw [e, e, e]
  omega

/-- Real Green-weighted energy of the unit central lag and its two
barycentric corrections. Local coordinates are 1-based. The offsets may
be negative, positive or outside the two runs. -/
def quadratic (r s g h j : ℤ) :=
  energy r s (G r) (G s) (triple g h j (((j:ℝ)-h)/((j:ℝ)-g)))

/-- Equation (3), with one absolute constant for both inequalities.
No symmetry or nonempty-support assumption is used. -/
theorem rectangle_bound {r s g h j : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (gh : g < h) (hj : h < j) :
    |quadratic r s g h j| ≤ 48 * (mass r s g h j : ℝ)^3 * ((j:ℝ)-g) ∧
    |quadratic r s g h j| ≤ 48 * (mass r s g h j : ℝ) * ((j:ℝ)-g)^3 := by
  let a := ((j:ℝ)-h)/((j:ℝ)-g)
  have hg : (g:ℝ) < h := by exact_mod_cast gh
  have jh : (h:ℝ) < j := by exact_mod_cast hj
  have hd : (0:ℝ) < (j:ℝ)-g := by linarith
  have a0 : 0 ≤ a := div_nonneg (by linarith) hd.le
  have a1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have ha : a * ((j:ℝ)-g) = (j:ℝ)-h := div_mul_cancel₀ _ hd.ne'
  have first : |quadratic r s g h j| ≤ 48 * (mass r s g h j : ℝ)^3 * ((j:ℝ)-g) := by
    rcases le_total r s with hrs | hsr
    · exact first_bound hrs gh hj a0 a1
    · have tr := first_bound hsr (neg_lt_neg hj) (neg_lt_neg gh)
        (sub_nonneg.mpr a1) (show 1-a ≤ 1 by linarith)
      rw [mass_transpose, ← triple_transpose, ← energy_transpose] at tr
      rw [Int.cast_neg, Int.cast_neg, show -(g:ℝ) - -(j:ℝ) = (j:ℝ)-g by ring] at tr
      exact tr
  refine ⟨first, ?_⟩
  rcases le_total (j-g) (mass r s g h j) with hm | hm
  · exact second_bound hr hs gh hj a0 a1 ha hm
  · have mn : (0:ℝ) ≤ mass r s g h j := by exact_mod_cast mass_nonneg r s g h j
    have hm' : (mass r s g h j : ℝ) ≤ (j:ℝ)-g := by exact_mod_cast hm
    apply first.trans
    calc
      _ = (48 * (mass r s g h j : ℝ) * ((j:ℝ)-g)) * (mass r s g h j : ℝ)^2 := by ring
      _ ≤ (48 * (mass r s g h j : ℝ) * ((j:ℝ)-g)) * ((j:ℝ)-g)^2 := by gcongr
      _ = _ := by ring

#print axioms energy_sbp
#print axioms rectangle_bound


/-- Actual cardinality of the signed lag fibre, including clipped cases. -/
theorem fibre (r s t : ℤ) :
    ((((run r ×ˢ run s).filter fun p => p.2-p.1=t).card):ℤ) = len r s t := by
  rw [← len_card]
  congr 1
  apply card_bij' (fun p _ => p.1) (fun i _ => (i,i+t))
  · rintro ⟨i,x⟩ h
    simp only [mem_filter, mem_product, run, mem_seg, rows] at h ⊢
    omega
  · intro i hi
    simp only [mem_filter, mem_product, run, mem_seg, rows] at hi ⊢
    omega
  · rintro ⟨i,x⟩ h
    simp only [mem_filter, Prod.mk.injEq] at h ⊢
    exact ⟨trivial, by omega⟩
  · intros; rfl

/-- The MA(1) covariance at the negative boundary on a consecutive run. -/
def cov (j y : ℤ) :=
  spike 0 (y-j) - (1/2:ℝ)*spike (-1) (y-j) - (1/2:ℝ)*spike 1 (y-j)

/-- Green's matrix times the covariance is the identity, entrywise.
This specializes the infinite lattice formula to the finite endpoints. -/
theorem G_inverse {n i j : ℤ} (hi : i ∈ run n) (hj : j ∈ run n) :
    (∑ y ∈ run n, G n i y * cov j y) = if i=j then 1 else 0 := by
  have hu := mem_seg.mp hj
  have c (t : ℤ) (ht : -1 ≤ t ∧ t ≤ 1) :
      (∑ y ∈ run n, spike t (y-j) * G n i y) = G n i (j+t) := by
    rw [spike_G hi, show clip n (j+t) = j+t by unfold clip; omega]
  have step : 2*min i j - min i (j + -1) - min i (j+1) =
      (if i = j then 1 else 0 : ℤ) := by split <;> omega
  have m := congrArg (fun t : ℤ => (t:ℝ)) step
  push_cast at m
  simp_rw [mul_comm (G n i _), cov, sub_mul, mul_assoc, sum_sub_distrib,
    ← mul_sum, c 0 (by omega), c (-1) (by omega), c 1 (by omega)]
  unfold G
  push_cast
  split <;> rename_i eq <;> simp [eq] at m ⊢ <;> (ring_nf at m ⊢ <;> linarith)

#print axioms fibre
#print axioms G_inverse

end Rectangle
