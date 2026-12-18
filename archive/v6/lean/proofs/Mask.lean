import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Interval

open Finset
noncomputable section
namespace Mask

/- All probabilities below are proved by finite counting. Each mask site
has one independent fair bit. A pattern specifies values on at most b
sites. The estimates allow overlaps between families of patterns. -/

variable {V I J : Type} [DecidableEq V] [Fintype V] [DecidableEq I]

def flip (v : V) (w : V → Bool) : V → Bool :=
  fun x => if x = v then !(w x) else w x

def swapBit (v : V) : (V → Bool) ≃ (V → Bool) where
  toFun := flip v
  invFun := flip v
  left_inv w := by funext x; by_cases h : x = v <;> simp [flip,h]
  right_inv w := by funext x; by_cases h : x = v <;> simp [flip,h]

def Matches (s : Finset V) (a w : V → Bool) : Prop :=
  ∀ v ∈ s, w v = a v

instance (s : Finset V) (a w : V → Bool) : Decidable (Matches s a w) := by
  unfold Matches
  infer_instance

omit [Fintype V] in
lemma match_insert (v : V) (s : Finset V) (a w : V → Bool) :
    Matches (insert v s) a w ↔ w v = a v ∧ Matches s a w := by
  simp [Matches]

omit [Fintype V] in
lemma match_flip (v : V) (s : Finset V) (hv : v ∉ s) (a w : V → Bool) :
    Matches s a (flip v w) ↔ Matches s a w := by
  have h : ∀ x ∈ s, flip v w x = w x := by
    intro x hx
    have hne : x ≠ v := fun e => hv (e ▸ hx)
    simp [flip,hne]
  unfold Matches
  exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]

/-- Sum of a weight over a cylinder, proved by flipping each specified bit. -/
theorem cylinder (s : Finset V) (a : V → Bool) (W : (V → Bool) → ℝ)
    (hw : ∀ v ∈ s, ∀ w, W (flip v w) = W w) :
    (∑ w, if Matches s a w then W w else 0) =
       (1/2 : ℝ)^s.card * ∑ w, W w := by
  induction s using Finset.induction_on with
  | empty => simp [Matches]
  | @insert v s hv ih =>
    let T := fun w => if Matches (insert v s) a w then W w else 0
    have step (w) : T w + T (swapBit v w) =
        if Matches s a w then W w else 0 := by
      change T w + T (flip v w) = _
      simp only [T, match_insert, match_flip v s hv, hw v (mem_insert_self ..)]
      have hneg : flip v w v = !(w v) := by simp [flip]
      rw [hneg]
      cases e : w v <;> cases e' : a v <;> simp
    have hsum := sum_congr (s₁ := (univ : Finset (V → Bool))) rfl (fun w _ => step w)
    rw [sum_add_distrib, Equiv.sum_comp (swapBit v) T,
        ih (fun x hx => hw x (mem_insert_of_mem hx))] at hsum
    rw [card_insert_of_not_mem hv, pow_succ]
    change (∑ w, T w) = _
    linarith

def hits (t : Finset I) (s : I → Finset V) (a : I → V → Bool) (w : V → Bool) :=
  (t.filter (fun i => Matches (s i) (a i) w)).card

lemma hits_insert {i : I} {t : Finset I} (hi : i ∉ t)
    (s : I → Finset V) (a : I → V → Bool) (w : V → Bool) :
    hits (insert i t) s a w = hits t s a w +
      (if Matches (s i) (a i) w then 1 else 0) := by
  unfold hits
  rw [filter_insert]
  split
  · rw [card_insert_of_not_mem (fun h => hi (mem_filter.mp h).1)]
  · simp

omit [DecidableEq I] in
lemma hits_flip (t : Finset I) (s : I → Finset V) (a : I → V → Bool)
    (v : V) (hv : ∀ i ∈ t, v ∉ s i) (w : V → Bool) :
    hits t s a (flip v w) = hits t s a w := by
  unfold hits
  exact congrArg Finset.card (filter_congr fun i hi => match_flip _ _ (hv i hi) _ _)


/-- For disjoint supports, the transform of the hit count contracts on
adding a pattern. No independence hypothesis on the random bits is used
apart from the uniform summation over the finite cube. -/
theorem transform (t : Finset I) (s : I → Finset V) (a : I → V → Bool) (b : ℕ)
    (hsize : ∀ i ∈ t, (s i).card ≤ b)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s i) (s j)) :
    (∑ w, (1/2:ℝ) ^ hits t s a w) ≤
    (1 - (1/2 : ℝ) ^ (b+1)) ^ t.card * ∑ _w : V → Bool, (1:ℝ) := by
  induction t using Finset.induction_on with
  | empty => simp [hits]
  | @insert i t hi ih =>
    let W := fun w => (1/2:ℝ) ^ hits t s a w
    have hin : i ∈ insert i t := mem_insert_self ..
    have hW : ∀ v ∈ s i, ∀ w, W (flip v w) = W w := by
      intro v hv w
      have hh : ∀ j ∈ t, v ∉ s j := by
        intro j hj
        exact disjoint_left.mp (hd i hin j (mem_insert_of_mem hj)
          (fun eq => hi (eq.symm ▸ hj))) hv
      exact congrArg (fun n : ℕ => (1/2:ℝ)^n) (hits_flip t s a v hh w)
    have step (w) :
        (1/2:ℝ) ^ hits (insert i t) s a w =
        W w - (1/2:ℝ) * (if Matches (s i) (a i) w then W w else 0) := by
      rw [hits_insert hi, pow_add]
      split <;> simp [W]
      ring
    have ih' := ih (fun j hj => hsize j (mem_insert_of_mem hj))
      (fun j hj k hk hne => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
    have hn : 0 ≤ ∑ w, W w := sum_nonneg (fun _ _ => by unfold W; positivity)
    have hr : 0 ≤ 1 - (1/2:ℝ) ^ (b+1) :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    rw [sum_congr rfl (fun w _ => step w), sum_sub_distrib, ←mul_sum,
        cylinder _ _ W hW, card_insert_of_not_mem hi, pow_succ]
    set r := 1 - (1/2:ℝ) ^ (b+1)
    calc
      _ = (1 - (1/2:ℝ) ^ ((s i).card+1)) * ∑ w, W w := by rw [pow_succ]; ring
      _ ≤ r * ∑ w, W w :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.succ_le_succ (hsize i hin))) _) hn
      _ ≤ r * (r ^ t.card * ∑ _w : V → Bool, (1:ℝ)) :=
        mul_le_mul_of_nonneg_left ih' hr
      _ = _ := by ring

lemma damp (u : ℝ) (hu' : u ≤ 1) (n : ℕ) :
    (1 + n*u)*(1-u)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, ←mul_assoc, mul_right_comm]
    have h1 : (1 + ((n:ℝ)+1)*u) * (1-u) ≤ 1 + n*u := by
      nlinarith [show 0 ≤ ((n:ℝ)+1)*u^2 by positivity]
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (sub_nonneg.mpr hu') n)).trans ih

lemma contraction (b : ℕ) :
    (1 - (1/2:ℝ)^(b+1))^(2^(b+3) : ℕ) ≤ 1/4 := by
  have h := damp ((1/2:ℝ)^(b+1))
    (pow_le_one₀ (by norm_num) (by norm_num)) (2^(b+3))
  have e : ((2^(b+3) : ℕ) : ℝ)*(1/2:ℝ)^(b+1) = 4 := by
    push_cast
    rw [show b+3 = b+1+2 by omega, pow_add, mul_right_comm, ←mul_pow]
    norm_num
  rw [e] at h
  linarith


omit [Fintype V] [DecidableEq I] in
lemma cover_bound (t : Finset I) (g : I → Finset V) (d : ℕ)
    (h : ∀ i ∈ t, (g i).card ≤ d) :
    (t.biUnion g).card ≤ t.card*d := by
  refine card_biUnion_le.trans ?_
  have e := sum_le_sum h
  simpa using e

omit [Fintype V] in
/-- Greedily keep patterns whose supports are disjoint. At most b*d+1
original candidates are charged to each retained candidate. -/
theorem packing (t : Finset I) (s : I → Finset V) (b d : ℕ)
    (hsize : ∀ i ∈ t, (s i).card ≤ b)
    (hdeg : ∀ v, (t.filter fun i => v ∈ s i).card ≤ d) :
    ∃ u ⊆ t, t.card ≤ u.card*(b*d+1) ∧
      ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (s i) (s j) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h0 : t = ∅
    · subst t
      exact ⟨∅, Subset.rfl, by simp⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h0
    let Vt := fun v => t.filter (fun j => v ∈ s j)
    let A := insert i ((s i).biUnion Vt)
    have his : i ∈ A := mem_insert_self ..
    have has : A ⊆ t := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hi
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hv).1
    have hA : A.card ≤ b*d+1 := by
      have aux := cover_bound (s i) Vt d (fun v _ => hdeg v)
      exact (card_insert_le ..).trans (Nat.add_le_add_right
        (aux.trans (Nat.mul_le_mul_right d (hsize i hi))) 1)
    have hdeg' : ∀ v, ((t \ A).filter fun j => v ∈ s j).card ≤ d := by
      intro v
      apply le_trans _ (hdeg v)
      exact card_le_card (fun j hj => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩)
    obtain ⟨u, hu, cub, dis⟩ := ih (t \ A) (sdiff_ssubset has ⟨i,his⟩)
      (fun j hj => hsize j (mem_sdiff.mp hj).1) hdeg'
    have aux : ∀ j ∈ u, Disjoint (s i) (s j) := by
      intro j hj
      apply disjoint_left.mpr
      intro v hv hvj
      have kj := mem_sdiff.mp (hu hj)
      exact kj.2 (mem_insert_of_mem (mem_biUnion.mpr
        ⟨v,hv, mem_filter.mpr ⟨kj.1,hvj⟩⟩))
    have hiu : i ∉ u := fun h => (mem_sdiff.mp (hu h)).2 his
    refine ⟨insert i u, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hi
      exact (mem_sdiff.mp (hu hj)).1
    · rw [card_insert_of_not_mem hiu, add_mul, one_mul]
      have hh := card_sdiff_add_card_inter t A
      have he : (t ∩ A).card ≤ A.card := card_le_card inter_subset_right
      omega
    · intro j hj k hk hne
      by_cases hji : j = i
      · subst j
        exact aux k (mem_of_mem_insert_of_ne hk (Ne.symm hne))
      have hj' := mem_of_mem_insert_of_ne hj hji
      by_cases hki : k = i
      · subst k
        exact (aux j hj').symm
      exact dis j hj' k (mem_of_mem_insert_of_ne hk hki) hne

/-- Finite one-family exponential moment estimate. The threshold u is
allowed to vary with the family. -/
theorem moment (t : Finset I) (s : I → Finset V) (a : I → V → Bool) (b d u : ℕ)
    (hsize : ∀ i ∈ t, (s i).card ≤ b)
    (hdeg : ∀ v, (t.filter fun i => v ∈ s i).card ≤ d)
    (hu : (2^(b+3)*u)*(b*d+1) ≤ t.card) :
    (∑ w, (2:ℝ)^u * (1/2:ℝ)^hits t s a w) ≤
       (1/2 : ℝ)^u * ∑ _w : V → Bool, (1:ℝ) := by
  obtain ⟨q, hq, hqc, hdis⟩ := packing t s b d hsize hdeg
  have hcount : 2^(b+3)*u ≤ q.card :=
    Nat.le_of_mul_le_mul_right (hu.trans hqc) (by omega)
  have hsub (w : V → Bool) : hits q s a w ≤ hits t s a w := by
    exact card_le_card (fun i hi => mem_filter.mpr
      ⟨hq (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)
  let r := 1-(1/2:ℝ)^(b+1)
  have hr : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hl : r ≤ 1 := sub_le_self _ (by positivity)
  have he : r^q.card ≤ (1/4:ℝ)^u := by
    refine (pow_le_pow_of_le_one hr hl hcount).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hr _) (contraction b) _
  have hn : 0 ≤ ∑ _w : V → Bool, (1:ℝ) := sum_nonneg (fun _ _ => by norm_num)
  have hsum : (∑ w, (1/2:ℝ)^hits t s a w) ≤ (1/4:ℝ)^u*∑ _w : V → Bool, (1:ℝ) := by
    have hd := transform q s a b (fun j hj => hsize j (hq hj)) hdis
    exact (sum_le_sum (fun w _ =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hsub w))).trans
      (hd.trans (mul_le_mul_of_nonneg_right he hn))
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (2:ℝ)^u by positivity)).trans ?_
  rw [←mul_assoc, ←mul_pow]
  norm_num


/-- A bound on the cardinality of the bad subset of the whole cube. The
same bits can be used in all families. Independence between families
is neither assumed nor required. -/
theorem bad_count (jobs : Finset J) (t : J → Finset I)
    (s : J → I → Finset V) (a : J → I → V → Bool) (b d : ℕ) (u : J → ℕ)
    (hsize : ∀ j ∈ jobs, ∀ i ∈ t j, (s j i).card ≤ b)
    (hdeg : ∀ j ∈ jobs, ∀ v, ((t j).filter fun i => v ∈ s j i).card ≤ d)
    (hu : ∀ j ∈ jobs, (2^(b+3)*u j)*(b*d+1) ≤ (t j).card) :
    ((univ.filter fun w => ∃ j ∈ jobs, hits (t j) (s j) (a j) w < u j).card : ℝ) ≤
       (∑ j ∈ jobs, (1/2:ℝ)^u j) * Fintype.card (V → Bool) := by
  let bad := fun w => ∃ j ∈ jobs, hits (t j) (s j) (a j) w < u j
  let cost := fun j w => (2:ℝ)^u j * (1/2:ℝ)^hits (t j) (s j) (a j) w
  have point (w : V → Bool) : (if bad w then (1:ℝ) else 0) ≤
      ∑ j ∈ jobs, cost j w := by
    split
    · next h =>
      obtain ⟨j,hj,hlo⟩ := h
      have hone : (2:ℝ)^u j * (1/2:ℝ)^u j = 1 := by rw [←mul_pow]; norm_num
      rw [←hone]
      refine le_trans ?_ (single_le_sum (f := fun i => cost i w)
        (fun i _ => by unfold cost; positivity) hj)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlo.le) (by positivity)
    · exact sum_nonneg (fun _ _ => by unfold cost; positivity)
  have bound := sum_le_sum (s := univ) (fun w _ => point w)
  have tot := sum_le_sum (s := jobs)
    (fun j hj => moment (t j) (s j) (a j) b d (u j) (hsize j hj) (hdeg j hj) (hu j hj))
  rw [sum_comm] at tot
  have final := bound.trans tot
  rw [←sum_filter, ←sum_mul] at final
  simpa [bad] using final

/-- Simultaneous pattern realization, with variable local thresholds. -/
theorem simultaneous (jobs : Finset J) (t : J → Finset I)
    (s : J → I → Finset V) (a : J → I → V → Bool) (b d : ℕ) (u : J → ℕ)
    (hsize : ∀ j ∈ jobs, ∀ i ∈ t j, (s j i).card ≤ b)
    (hdeg : ∀ j ∈ jobs, ∀ v, ((t j).filter fun i => v ∈ s j i).card ≤ d)
    (hu : ∀ j ∈ jobs, (2^(b+3)*u j)*(b*d+1) ≤ (t j).card)
    (hbudget : ∑ j ∈ jobs, (1/2:ℝ)^u j < 1) :
    ∃ w, ∀ j ∈ jobs, u j ≤ hits (t j) (s j) (a j) w := by
  have hbad := bad_count jobs t s a b d u hsize hdeg hu
  have hp : (0:ℝ) < Fintype.card (V → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt := hbad.trans_lt (mul_lt_mul_of_pos_right hbudget hp)
  by_contra h
  push_neg at h
  have hall : (univ.filter fun w => ∃ j ∈ jobs, hits (t j) (s j) (a j) w < u j)
      = univ := by
    ext w
    exact mem_filter.trans ⟨fun e => e.1,fun hw => ⟨hw,h w⟩⟩
  rw [hall, card_univ, one_mul] at hlt
  exact (lt_irrefl _ hlt)


/- Apply these estimates to the graph of forbidden differences. A
candidate consists of one or two endpoints; the random part can be a
singleton when the other endpoint is in a deterministic prefix. -/

def Independent (N : V → Finset V) (W : Finset V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ N x, y ∉ W

def select (N : V → Finset V) (w : V → Bool) :=
  univ.filter (fun x => w x = true ∧ ∀ y ∈ N x, w y = false)

def support (N : V → Finset V) (E : Finset V) :=
  E.biUnion (fun x => insert x (N x))

def target (E : Finset V) (v : V) : Bool :=
  if v ∈ E then true else false

theorem select_independent (N : V → Finset V) (w : V → Bool) :
    Independent N (select N w) := by
  intro x hx y hy hy'
  have h₀ := (mem_filter.mp hx).2.2 y hy
  have h₁ := (mem_filter.mp hy').2.1
  simp [h₀] at h₁

theorem mask_match (N : V → Finset V) (E : Finset V) (he : Independent N E)
    (w : V → Bool) :
    Matches (support N E) (target E) w ↔ E ⊆ select N w := by
  constructor
  · intro h x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · have xv : x ∈ support N E :=
        mem_biUnion.mpr ⟨x, hx, mem_insert_self ..⟩
      simpa [target, hx] using h x xv
    · intro y hy
      have yv : y ∈ support N E :=
        mem_biUnion.mpr ⟨x, hx, mem_insert_of_mem hy⟩
      simpa [target, he x hx y hy] using h y yv
  · intro h v hv
    obtain ⟨x,hx,hv'⟩ := mem_biUnion.mp hv
    have hs := (mem_filter.mp (h hx)).2
    rcases mem_insert.mp hv' with rfl | hy
    · simpa [target,hx] using hs.1
    · simpa [target, he x hx v hy] using hs.2 v hy

omit [Fintype V] in
lemma support_bound (N : V → Finset V) (E : Finset V) (r k : ℕ)
    (hn : ∀ v, (N v).card ≤ r) (he : E.card ≤ k) :
    (support N E).card ≤ k*(r+1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (r+1) he)
  exact cover_bound E _ _ (fun v _ =>
    (card_insert_le ..).trans (Nat.add_le_add_right (hn v) 1))

omit [Fintype V] [DecidableEq I] in
lemma incidence_bound (N : V → Finset V) (t : Finset I) (E : I → Finset V)
    (r c : ℕ) (hn : ∀ v, (N v).card ≤ r) (hs : ∀ x y, y ∈ N x → x ∈ N y)
    (hc : ∀ v, (t.filter fun i => v ∈ E i).card ≤ c) (v : V) :
    (t.filter fun i => v ∈ support N (E i)).card ≤ (r+1)*c := by
  classical
  let T := fun x => t.filter (fun i => x ∈ E i)
  have hs' : t.filter (fun i => v ∈ support N (E i)) ⊆
      (insert v (N v)).biUnion T := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hi₂
    refine mem_biUnion.mpr ⟨x,?_,mem_filter.mpr ⟨hi₁,hx⟩⟩
    rcases mem_insert.mp hv with rfl | hv'
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (hs _ _ hv')
  exact (card_le_card hs').trans
    ((cover_bound (insert v (N v)) T c (fun x _ => hc x)).trans
      (Nat.mul_le_mul_right c ((card_insert_le ..).trans (Nat.add_le_add_right (hn v) 1))))

/-- Number of candidate indices whose endpoints are all retained. -/
def retained (t : Finset I) (E : I → Finset V) (W : Finset V) :=
  (t.filter (fun i => E i ⊆ W)).card

/-- One common independent set supplies every family. In applications
r is the graph degree bound, k=2, and c is the maximal incidence of a
vertex in any one family (1 for a matching, 2 for ordered sums). -/
theorem graph_selection (N : V → Finset V) (jobs : Finset J)
    (t : J → Finset I) (E : J → I → Finset V) (r k c : ℕ) (u : J → ℕ)
    (hn : ∀ v, (N v).card ≤ r) (hs : ∀ x y, y ∈ N x → x ∈ N y)
    (he : ∀ j ∈ jobs, ∀ i ∈ t j, Independent N (E j i))
    (hk : ∀ j ∈ jobs, ∀ i ∈ t j, (E j i).card ≤ k)
    (hc : ∀ j ∈ jobs, ∀ v, ((t j).filter fun i => v ∈ E j i).card ≤ c)
    (hu : ∀ j ∈ jobs,
       (2^(k*(r+1)+3)*u j)*(k*(r+1)*((r+1)*c)+1) ≤ (t j).card)
    (hbudget : ∑ j ∈ jobs, (1/2:ℝ)^u j < 1) :
    ∃ W : Finset V, Independent N W ∧
       ∀ j ∈ jobs, u j ≤ retained (t j) (E j) W := by
  obtain ⟨w,hw⟩ := simultaneous jobs t
    (fun j i => support N (E j i)) (fun j i => target (E j i))
    (k*(r+1)) ((r+1)*c) u
    (fun j hj i hi => support_bound N (E j i) r k hn (hk j hj i hi))
    (fun j hj => incidence_bound N (t j) (E j) r c hn hs (hc j hj))
    hu hbudget
  refine ⟨select N w,select_independent N w,?_⟩
  intro j hj
  refine (hw j hj).trans ?_
  apply le_of_eq
  exact congrArg Finset.card (filter_congr fun i hi =>
    mask_match N (E j i) (he j hj i hi) w)


/-- Elementary domination of arbitrary fixed polynomial growth by 2^n. -/
theorem poly_vs_exp (degree C : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C*n^degree < 2^n := by
  have base : ∀ n : ℕ, n < 2^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  induction degree generalizing C with
  | zero =>
    refine ⟨C, fun n hn => ?_⟩
    simpa using hn.trans_lt (base n)
  | succ r ih =>
    obtain ⟨N,hN⟩ := ih (C*3^(r+1))
    refine ⟨2*N+2,fun n hn => ?_⟩
    let m := n/2
    have hm : N ≤ m := by unfold m; omega
    have h3 : n ≤ 3*m := by unfold m; omega
    have h2 : m+m ≤ n := by unfold m; omega
    calc
      C*n^(r+1) ≤ C*(3*m)^(r+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = C*3^(r+1)*m^r*m := by rw [mul_pow, pow_succ m]; ring
      _ ≤ 2^m*m := Nat.mul_le_mul_right _ (hN m hm).le
      _ < 2^m*2^m := Nat.mul_lt_mul_of_pos_left (base m) (by positivity)
      _ = 2^(m+m) := (pow_add ..).symm
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) h2

theorem budget (jobs : Finset J) (u : J → ℕ) (x : ℕ)
    (hcount : jobs.card < 2^x) (hx : ∀ j ∈ jobs, x ≤ u j) :
    ∑ j ∈ jobs, (1/2:ℝ)^u j < 1 := by
  have hbound : (jobs.card:ℝ) < (2:ℝ)^x := by exact_mod_cast hcount
  calc
    _ ≤ ∑ _j ∈ jobs, (1/2:ℝ)^x :=
      sum_le_sum (fun j hj => pow_le_pow_of_le_one
        (by norm_num) (by norm_num) (hx j hj))
    _ = jobs.card * (1/2:ℝ)^x := by simp
    _ < (2:ℝ)^x * (1/2:ℝ)^x := mul_lt_mul_of_pos_right hbound (by positivity)
    _ = 1 := by rw [←mul_pow]; norm_num

def cost (r k c : ℕ) : ℕ :=
  2^(k*(r+1)+3)*(k*(r+1)*((r+1)*c)+1)

lemma threshold (n K x : ℕ) (hK : 0 < K) (hx : 0 < x) (h : K*x ≤ n) :
    x ≤ n/K ∧ K*(n/K) ≤ n ∧ n ≤ 2*K*(n/K) := by
  have hl : x ≤ n/K := (Nat.le_div_iff_mul_le hK).mpr (by rwa [Nat.mul_comm])
  refine ⟨hl,Nat.mul_div_le n K,?_⟩
  have hr := Nat.mod_lt n hK
  have hq := Nat.mod_add_div n K
  have hk : K ≤ K*(n/K) := by
    simpa using Nat.mul_le_mul_left K (show 1 ≤ n/K from hx.trans_le hl)
  rw [mul_assoc]
  omega

/-- Arbitrarily many polynomially bounded families, with their sizes
allowed to vary. A single independent set retains a constant fraction of
each family whenever even the smallest family grows linearly in x. -/
theorem graph_asymptotic (r k c degree C : ℕ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ (V I J : Type) [DecidableEq V] [Fintype V] [DecidableEq I]
      (N : V → Finset V) (jobs : Finset J)
      (t : J → Finset I) (E : J → I → Finset V),
      (∀ v, (N v).card ≤ r) →
      (∀ u v, v ∈ N u → u ∈ N v) →
      (∀ j ∈ jobs, ∀ i ∈ t j, Independent N (E j i)) →
      (∀ j ∈ jobs, ∀ i ∈ t j, (E j i).card ≤ k) →
      (∀ j ∈ jobs, ∀ v, ((t j).filter fun i => v ∈ E j i).card ≤ c) →
      jobs.card ≤ C*x^degree →
      (∀ j ∈ jobs, cost r k c * x ≤ (t j).card) →
      ∃ W : Finset V, Independent N W ∧
        ∀ j ∈ jobs, (t j).card ≤ 2 * cost r k c * retained (t j) (E j) W := by
  obtain ⟨n₀,h₀⟩ := poly_vs_exp degree C
  refine ⟨n₀+1,?_⟩
  intro x hx V I J _ _ _ N jobs t E hN hs he hk hc hj hh
  let K := cost r k c
  let u := fun j => (t j).card / K
  have hK : 0 < K := by unfold K cost; positivity
  have hu : ∀ j ∈ jobs, x ≤ u j ∧ K*u j ≤ (t j).card ∧
      (t j).card ≤ 2*K*u j :=
    fun j h => threshold _ K x hK (by omega) (hh j h)
  have hb := budget jobs u x (hj.trans_lt (h₀ x (by omega))) (fun j h => (hu j h).1)
  obtain ⟨W,hW,hfinal⟩ := graph_selection N jobs t E r k c u hN hs he hk hc
    (fun j h => by
      have hg := (hu j h).2.1
      unfold K cost at hg
      rwa [mul_right_comm]) hb
  exact ⟨W,hW,fun j h => (hu j h).2.2.trans (Nat.mul_le_mul_left _ (hfinal j h))⟩


/- Ordered pairs, with a fixed prefix and an arbitrary eligible set.
For a given shift the first coordinate determines the second one and
vice versa. This applies to fixed sums as well as fixed differences. -/

omit [Fintype V] in
lemma pair_incidence (t : Finset V) (y : V → V)
    (hi : ∀ a ∈ t, ∀ b ∈ t, y a = y b → a = b)
    (A : Finset V) (v : V) :
    (t.filter fun i => v ∈ ({i, y i} : Finset V) ∩ A).card ≤ 2 := by
  let s := t.filter (fun i => v = y i)
  have hs : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',h₁⟩ := mem_filter.mp ha
    obtain ⟨hb',h₂⟩ := mem_filter.mp hb
    exact hi a ha' b hb' (h₁.symm.trans h₂)
  have hsub : t.filter (fun i => v ∈ ({i, y i} : Finset V) ∩ A) ⊆ insert v s := by
    intro i he
    obtain ⟨hit,hv⟩ := mem_filter.mp he
    rcases mem_insert.mp (mem_inter.mp hv).1 with e | e
    · exact mem_insert.mpr (Or.inl e.symm)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hit,mem_singleton.mp e⟩)
  exact (card_le_card hsub).trans ((card_insert_le ..).trans (by omega))

omit [Fintype V] in
lemma append_prefix (N : V → Finset V) (A P W : Finset V)
    (hs : ∀ a b, b ∈ N a → a ∈ N b)
    (hp : Independent N P) (ha : ∀ x ∈ P, ∀ y ∈ N x, y ∉ A)
    (hw : Independent N W) : Independent N (P ∪ (W ∩ A)) := by
  intro x hx y hy h
  rcases mem_union.mp hx with hx₁ | hx₂ <;> rcases mem_union.mp h with hy₁ | hy₂
  · exact hp x hx₁ y hy hy₁
  · exact ha x hx₁ y hy (mem_inter.mp hy₂).2
  · exact ha y hy₁ x (hs _ _ hy) (mem_inter.mp hx₂).2
  · exact hw x (mem_inter.mp hx₂).1 y hy (mem_inter.mp hy₂).1

/-- Prefix P is forced. Only points of A are available for random choice.
For each job j the candidates are pairs (i,y j i), indexed by i in t j.
The count on the right is of actual ordered pairs in the output mask.
A candidate can meet P at one or both endpoints. -/
theorem pairs_with_prefix (r degree C : ℕ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ (V J : Type) [DecidableEq V] [Fintype V]
      (N : V → Finset V) (A P : Finset V) (jobs : Finset J)
      (t : J → Finset V) (y : J → V → V),
      (∀ v, (N v).card ≤ r) →
      (∀ a b, b ∈ N a → a ∈ N b) →
      Independent N P →
      (∀ i ∈ P, ∀ z ∈ N i, z ∉ A) →
      (∀ j ∈ jobs, ∀ a ∈ t j, ∀ b ∈ t j, y j a = y j b → a = b) →
      (∀ j ∈ jobs, ∀ i ∈ t j, ({i, y j i} : Finset V) ⊆ P ∪ A) →
      (∀ j ∈ jobs, ∀ i ∈ t j, Independent N {i, y j i}) →
      jobs.card ≤ C*x^degree →
      (∀ j ∈ jobs, cost r 2 2 * x ≤ (t j).card) →
      ∃ W : Finset V, P ⊆ W ∧ W ⊆ P ∪ A ∧ Independent N W ∧
        ∀ j ∈ jobs, (t j).card ≤
          2*cost r 2 2*((t j).filter fun i => i ∈ W ∧ y j i ∈ W).card := by
  obtain ⟨x₀,h₀⟩ := graph_asymptotic r 2 2 degree C
  refine ⟨x₀,?_⟩
  intro x hx V J _ _ N A P jobs t y hn hs hp ha hi hsub he hj hh
  let E := fun j i => ({i, y j i} : Finset V) ∩ A
  have he' : ∀ j ∈ jobs, ∀ i ∈ t j, Independent N (E j i) := by
    intro j hm i hit z hz v hv hz'
    exact he j hm i hit z (mem_inter.mp hz).1 v hv (mem_inter.mp hz').1
  have hk : ∀ j ∈ jobs, ∀ i ∈ t j, (E j i).card ≤ 2 := by
    intro j hm i hit
    exact (card_le_card inter_subset_left).trans
      ((card_insert_le ..).trans (by simp))
  obtain ⟨W, hw, hwc⟩ := h₀ x hx V V J N jobs t E hn hs he' hk
    (fun j hm => pair_incidence (t j) (y j) (hi j hm) A) hj hh
  refine ⟨P ∪ (W ∩ A),subset_union_left,?_,
    append_prefix N A P W hs hp ha hw,?_⟩
  · intro z hz
    rcases mem_union.mp hz with h₁ | h₂
    · exact mem_union_left _ h₁
    · exact mem_union_right _ (mem_inter.mp h₂).2
  · intro j hm
    refine (hwc j hm).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i h
    obtain ⟨hit,hw'⟩ := mem_filter.mp h
    have hboth : ({i, y j i} : Finset V) ⊆ P ∪ (W ∩ A) := by
      intro z hz
      rcases mem_union.mp (hsub j hm i hit hz) with h₁ | h₂
      · exact mem_union_left _ h₁
      · exact mem_union_right _ (mem_inter.mpr ⟨hw' (mem_inter.mpr ⟨hz,h₂⟩),h₂⟩)
    exact mem_filter.mpr ⟨hit, hboth (mem_insert_self ..),
      hboth (mem_insert_of_mem (mem_singleton_self _))⟩


/- Arithmetic for the deterministic prefix in the auxiliary construction.
Here L is floor(sqrt D). We use a subset of the possible representations,
rather than an asymptotic estimate for the length of a truncated interval. -/
def pref (L a : ℕ) : Prop := a ≤ L ∧ a % 6 ≤ 2

theorem prefix_safe (D L a b : ℕ) (h : L < D) (ha : pref L a) (hb : pref L b) :
    a ≠ b+3 ∧ a < b+D := by
  unfold pref at ha hb
  omega

/-- The chosen shift e is 0 or 3, independent of the representation.
The count gives a lower bound for s(t)+s(t-3), including small t. -/
theorem prefix_sums (L t : ℕ) (hl : 24 ≤ L) (ht : 2*t ≤ 3*L) :
    ∃ e : ℕ, (e = 0 ∨ e = 3) ∧ ∃ pairs : Finset (ℕ × ℕ),
       t+1 ≤ 48*pairs.card ∧
       ∀ q ∈ pairs, pref L q.1 ∧ pref L q.2 ∧ q.1+q.2+e = t := by
  let e := t%6 - t%3
  let f : ℕ → ℕ × ℕ :=
    fun i => (6*(t/12+i), 6*(t/6-(t/12+i)) + t%3)
  have he : e = 0 ∨ e = 3 := by unfold e; omega
  refine ⟨e, he, (range (t/48+1)).image f, ?_, ?_⟩
  · have hi : Function.Injective f := by
      intro i j hij
      have h := congrArg Prod.fst hij
      simp [f] at h
      omega
    rw [card_image_of_injective _ hi, card_range]
    omega
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have h := mem_range.mp hi
    simp only [pref, f, e]
    omega

/-- For intermediate sums choose x=6i with i at most L/24.
Every y=t-x is strictly outside the prefix's forbidden neighborhood. -/
theorem middle_candidates (L D t : ℕ) (hl : 24 ≤ L) (hd : 100*L ≤ D)
    (ht : 3*L < 2*t) (ht' : t < 100*L) :
    ∃ xs : Finset ℕ, t+1 ≤ 2400*xs.card ∧ L ≤ 24*xs.card ∧
      (∀ x ∈ xs, pref L x ∧ x ≤ t ∧ L+3 < t-x ∧ t-x < D) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, t-x = t-y → x = y := by
  let f : ℕ → ℕ := fun i => 6*i
  let xs := (range (L/24+1)).image f
  have hi : Function.Injective f := by intro i j h; unfold f at h; omega
  have he : xs.card = L/24+1 := by
    unfold xs
    rw [card_image_of_injective _ hi, card_range]
  have hb (x) (hx : x ∈ xs) : pref L x ∧ x ≤ t ∧ L+3 < t-x ∧ t-x < D := by
    obtain ⟨i, hh, rfl⟩ := mem_image.mp hx
    have h := mem_range.mp hh
    unfold pref f
    omega
  refine ⟨xs, by omega, by omega, hb, ?_⟩
  intro x hx y hy heq
  have h₁ := (hb x hx).2.1
  have h₂ := (hb y hy).2.1
  omega

/-- Linear slack after deleting the prefix neighborhoods and the
coincident or forbidden ordered pairs in the large-sum range. -/
theorem large_sum_slack (n L t m : ℕ) (hl : 24 ≤ L) (ht : 100*L ≤ t)
    (ht' : 10*t ≤ 11*n)
    (hm : min (t+1) (8*n/5-t-1) ≤ m + 22*(L+1)+11) :
    t+1 ≤ 5*m := by omega

theorem difference_slack (n L m : ℕ) (hl : 24 ≤ L) (ht : 1000*L ≤ n)
    (hm : n/4 ≤ m+22*(L+1)) : n ≤ 5*m := by omega


/-- Common scale formulation for both random constructions. For the
fillers use L=p and r=20. For the mask use L=floor(sqrt D), r=10.
For either one the total number of jobs is at most a fixed constant
times L^10. Counts of candidates are counts BEFORE random deletion. -/
theorem construction_scale (r C : ℕ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ (V J : Type) [DecidableEq V] [Fintype V]
      (N : V → Finset V) (A P : Finset V) (jobs : Finset J)
      (t : J → Finset V) (y : J → V → V),
      (∀ v, (N v).card ≤ r) →
      (∀ a b, b ∈ N a → a ∈ N b) →
      Independent N P →
      (∀ i ∈ P, ∀ z ∈ N i, z ∉ A) →
      (∀ j ∈ jobs, ∀ a ∈ t j, ∀ b ∈ t j, y j a = y j b → a = b) →
      (∀ j ∈ jobs, ∀ i ∈ t j, ({i, y j i} : Finset V) ⊆ P ∪ A) →
      (∀ j ∈ jobs, ∀ i ∈ t j, Independent N {i, y j i}) →
      jobs.card ≤ C*L^10 →
      (∀ j ∈ jobs, L ≤ 24*(t j).card) →
      ∃ W : Finset V, P ⊆ W ∧ W ⊆ P ∪ A ∧ Independent N W ∧
        ∀ j ∈ jobs, (t j).card ≤
          2*cost r 2 2*((t j).filter fun i => i ∈ W ∧ y j i ∈ W).card := by
  let K := 24 * cost r 2 2
  have hK : 0 < K := by unfold K cost; positivity
  obtain ⟨x₀,h₀⟩ := pairs_with_prefix r 10 (C*(2*K)^10)
  refine ⟨K*(x₀+1),?_⟩
  intro L hl V J _ _ N A P jobs t y hn hs hp ha hi hsub he hj hh
  obtain ⟨hx,hi₁,hi₂⟩ := threshold L K (x₀+1) hK (by omega) hl
  apply h₀ (L/K) (by omega) V J N A P jobs t y hn hs hp ha hi hsub he
  · have hj' := hj.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hi₂ 10))
    rw [mul_pow, ←mul_assoc] at hj'
    exact hj'
  · intro j hm
    have h := hi₁.trans (hh j hm)
    change 24 * cost r 2 2 * (L/K) ≤ _ at h
    rw [mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)

#print axioms bad_count
#print axioms graph_selection
#print axioms graph_asymptotic
#print axioms pairs_with_prefix
#print axioms prefix_sums
#print axioms middle_candidates
#print axioms large_sum_slack
#print axioms difference_slack
#print axioms construction_scale
end Mask
