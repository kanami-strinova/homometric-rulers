import Mask

/- Application of the finite probability estimate to the actual auxiliary
   mask. Difference jobs use the nonnegative displacement, since reversing
   the two endpoints gives the negative displacement. Every sum job counts
   ordered representations. -/
open Finset
namespace LowMask

abbrev V (n : ℕ) := Fin (n+1)
abbrev Job := Bool × ℕ
variable {n D L : ℕ}

def forbidden (D : ℕ) : Finset ℤ :=
  {3,-3,(D:ℤ),-(D:ℤ),2*(D:ℤ),-(2*(D:ℤ)),3*(D:ℤ),-(3*(D:ℤ)),4*(D:ℤ),-(4*(D:ℤ))}

lemma ten (D : ℕ) : (forbidden D).card ≤ 10 := by
  unfold forbidden
  repeat' first | apply (card_insert_le ..).trans; apply Nat.add_le_add_right
                | simp only [card_singleton, le_refl]

def shift (x y : V n) : ℤ := (y.val:ℤ)-x.val
def adj (D : ℕ) (x : V n) := univ.filter (fun y => shift x y ∈ forbidden D)

@[simp] lemma edge (x y : V n) : y ∈ adj D x ↔ shift x y ∈ forbidden D := by
  simp [adj]

lemma degree (x : V n) : (adj D x).card ≤ 10 := by
  refine le_trans ?_ (ten D)
  apply card_le_card_of_injOn (shift x) (fun y hy => (edge x y).mp hy)
  intro u _ v _ e
  apply Fin.ext
  unfold shift at e
  omega

lemma symm (x y : V n) (h : y ∈ adj D x) : x ∈ adj D y := by
  simp only [edge, shift, forbidden, mem_insert, mem_singleton] at h ⊢
  omega

lemma no_loop (hd : 0 < D) (x : V n) : x ∉ adj D x := by
  simp only [edge, shift, forbidden, mem_insert, mem_singleton]
  omega

def forced (n L : ℕ) : Finset (V n) :=
  univ.filter (fun x => x.val ≤ L ∧ x.val%6 ≤ 2)

lemma pref_iff (x : V n) : x ∈ forced n L ↔ Mask.pref L x.val := by
  simp [forced, Mask.pref]

lemma pref_ind (hd : L < D) : Mask.Independent (adj D) (forced n L) := by
  intro x hx y hy hy'
  obtain ⟨a,b⟩ := Mask.prefix_safe D L _ _ hd ((pref_iff x).mp hx) ((pref_iff y).mp hy')
  obtain ⟨c,d⟩ := Mask.prefix_safe D L _ _ hd ((pref_iff y).mp hy') ((pref_iff x).mp hx)
  simp only [edge, shift, forbidden, mem_insert, mem_singleton] at hy
  omega

def excluded (n D L : ℕ) : Finset (V n) :=
  (univ.filter fun x : V n => x.val ≤ L).biUnion (fun x => insert x (adj D x))

lemma excluded_card : (excluded n D L).card ≤ 11*(L+1) := by
  have h : (univ.filter fun x : V n => x.val ≤ L).card ≤ L+1 := by
    rw [← card_range (L+1)]
    apply card_le_card_of_injOn Fin.val
    · intro x hx; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    · intro x _ y _ e; exact Fin.ext e
  unfold excluded
  refine le_trans (Mask.cover_bound _ _ 11 ?_) ?_
  · intro x _
    exact (card_insert_le ..).trans (Nat.add_le_add_right (degree x) 1)
  · omega

def avail (n D L : ℕ) := (univ.filter fun x : V n => x.val ≤ 4*n/5) \ excluded n D L

lemma pref_avoid (x : V n) (hx : x ∈ forced n L) (y : V n) (hy : y ∈ adj D x) :
    y ∉ avail n D L := by
  intro p
  exact (mem_sdiff.mp p).2 (mem_biUnion.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _, ((pref_iff x).mp hx).1⟩,mem_insert_of_mem hy⟩)

def point (n t : ℕ) : V n := ⟨min t n, by omega⟩

def mate (j : Job) (x : V n) : V n :=
  point n (if j.1 then j.2-x.val else j.2+x.val)

def raw (n : ℕ) (j : Job) : Finset (V n) :=
  univ.filter fun x => x.val ≤ 4*n/5 ∧
    if j.1 then x.val ≤ j.2 ∧ j.2-x.val ≤ 4*n/5 else j.2+x.val ≤ 4*n/5

lemma raw_values {j : Job} {x : V n} (hx : x ∈ raw n j) :
    x.val ≤ 4*n/5 ∧ (mate j x).val ≤ 4*n/5 ∧
      (if j.1 then (mate j x).val + x.val = j.2 else (mate j x).val = j.2+x.val) := by
  rcases j with ⟨b,t⟩
  cases b <;> simp [raw, mate, point] at hx ⊢ <;> omega

lemma mate_inj {j : Job} {x y : V n} (hx : x ∈ raw n j) (hy : y ∈ raw n j)
    (e : mate j x = mate j y) : x = y := by
  have h := (raw_values hx).2.2
  have k := (raw_values hy).2.2
  apply Fin.ext
  rw [e] at h
  by_cases hb : j.1 = true <;> simp [hb] at h k <;> omega

lemma raw_diff {t : ℕ} (ht : 20*t ≤ 11*n) :
    n/4 ≤ (raw n (false,t)).card := by
  rw [← card_range (n/4)]
  apply card_le_card_of_injOn (point n)
  · intro i hi
    simp [point, raw] at hi ⊢
    omega
  · intro i hi j hj e
    have a := congrArg Fin.val e
    simp [point] at hi hj a
    omega

lemma raw_sum (t : ℕ) :
    min (t+1) (8*n/5-t-1) ≤ (raw n (true,t)).card := by
  rw [← card_range (min (t+1) (8*n/5-t-1))]
  apply card_le_card_of_injOn (fun i => point n (t-4*n/5+i))
  · intro i hi
    simp [point, raw] at hi ⊢
    omega
  · intro i hi j hj e
    have a := congrArg Fin.val e
    simp [point] at hi hj a
    omega

def candidates (n D L : ℕ) (j : Job) :=
  (raw n j).filter fun x => x ∈ forced n L ∪ avail n D L ∧
    mate j x ∈ forced n L ∪ avail n D L ∧ mate j x ∉ adj D x

lemma pairs_safe (hd : 0 < D) (j : Job) (i : V n) (hi : i ∈ candidates n D L j) :
    Mask.Independent (adj D) {i,mate j i} := by
  have he := (mem_filter.mp hi).2.2.2
  intro x hx y hy hy'
  simp only [mem_insert, mem_singleton] at hx hy'
  rcases hx with rfl|rfl <;> rcases hy' with rfl|rfl
  · exact no_loop hd _ hy
  · exact he hy
  · exact he (symm _ _ hy)
  · exact no_loop hd _ hy

lemma available {i : V n} (h : i.val ≤ 4*n/5) (e : i ∉ excluded n D L) :
    i ∈ forced n L ∪ avail n D L :=
  mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, e⟩)

lemma deletions (j : Job) :
    (raw n j).card ≤ (candidates n D L j).card + 22*(L+1) +
      ((raw n j).filter fun i => mate j i ∈ adj D i).card := by
  let E := excluded n D L
  let T := (raw n j).filter fun i => mate j i ∈ E
  let B := (raw n j).filter fun i => mate j i ∈ adj D i
  have hT : T.card ≤ E.card := by
    apply card_le_card_of_injOn (mate j) (fun i hi => (mem_filter.mp hi).2)
    intro x hx y hy e
    exact mate_inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  have hE : E.card ≤ 11*(L+1) := excluded_card
  have h : raw n j ⊆ candidates n D L j ∪ E ∪ T ∪ B := by
    intro i hi
    by_cases ea : i ∈ E
    · simp [ea]
    by_cases eb : mate j i ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi, eb⟩))
    by_cases ec : mate j i ∈ adj D i
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, ec⟩)
    have h1 : i ∈ candidates n D L j := mem_filter.mpr
      ⟨hi, available (raw_values hi).1 ea, available (raw_values hi).2.1 eb, ec⟩
    simp [h1]
  have h1 := card_le_card h
  have h2 := card_union_le (candidates n D L j ∪ E ∪ T) B
  have h3 := card_union_le (candidates n D L j ∪ E) T
  have h4 := card_union_le (candidates n D L j) E
  change _ ≤ _ + B.card
  omega

lemma diff_count {t : ℕ} (hl : 24 ≤ L) (hn : 1000*L ≤ n) (ht : 20*t ≤ 11*n)
    (ok : (t:ℤ) ∉ forbidden D) : n ≤ 5*(candidates n D L (false,t)).card := by
  have h := deletions (n:=n) (D:=D) (L:=L) (false,t)
  have eq : ((raw n (false,t)).filter fun i => mate (false,t) i ∈ adj D i) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx
    have e := (raw_values hx).2.2
    simp only [Bool.false_eq_true, if_false] at e
    rw [edge, shift, show ((mate (false,t) x).val:ℤ)-x.val=t by omega]
    exact ok
  rw [eq,card_empty] at h
  exact Mask.difference_slack n L _ hl hn ((raw_diff ht).trans (by simpa using h))

lemma sum_count {t : ℕ} (hl : 24 ≤ L) (ht : 100*L ≤ t) (ht' : 10*t ≤ 11*n) :
    t+1 ≤ 5*(candidates n D L (true,t)).card := by
  have h := deletions (n:=n) (D:=D) (L:=L) (true,t)
  have c : ((raw n (true,t)).filter fun i => mate (true,t) i ∈ adj D i).card ≤ 10 := by
    refine le_trans ?_ (ten D)
    apply card_le_card_of_injOn (fun i => shift i (mate (true,t) i))
      (fun i hi => (edge ..).mp (mem_filter.mp hi).2)
    intro x hx y hy e
    have h1 := (raw_values (mem_filter.mp hx).1).2.2
    have h2 := (raw_values (mem_filter.mp hy).1).2.2
    simp only [if_true] at h1 h2
    apply Fin.ext
    change ((mate (true,t) x).val:ℤ)-x.val = ((mate (true,t) y).val:ℤ)-y.val at e
    omega
  exact Mask.large_sum_slack n L t _ hl ht ht' ((raw_sum t).trans (by omega))

lemma clear {x y : V n} (hx : x.val ≤ L) (hy : L+3 < y.val) (hd : y.val < D) :
    y ∉ adj D x := by
  simp only [edge, shift, forbidden, mem_insert, mem_singleton]
  omega

lemma middle_count {t : ℕ} (hl : 24 ≤ L) (hn : 1000*L ≤ n) (hd : 100*L ≤ D)
    (ht : 3*L < 2*t) (ht' : t < 100*L) :
    t+1 ≤ 2400*(candidates n D L (true,t)).card ∧
    L ≤ 24*(candidates n D L (true,t)).card := by
  obtain ⟨xs,tc,lc,ok,_⟩ := Mask.middle_candidates L D t hl hd ht ht'
  have sub : xs.card ≤ (candidates n D L (true,t)).card := by
    apply card_le_card_of_injOn (point n)
    · intro x hx
      obtain ⟨px,xt,lo,hi⟩ := ok x hx
      let u := point n x
      let v := mate (true,t) u
      have eq : u.val=x := by simp [u,point]; omega
      have ey : v.val=t-x := by simp [v, mate, eq, point]; omega
      have ux : u ∈ forced n L := (pref_iff _).mpr (by rwa [eq])
      have xu : u.val ≤ L := by rw [eq]; exact px.1
      have vy : v ∉ excluded n D L := by
        intro p
        obtain ⟨i,hi',hp⟩ := mem_biUnion.mp p
        have ix := (mem_filter.mp hi').2
        rcases mem_insert.mp hp with e|h
        · have e' := congrArg Fin.val e
          omega
        · exact clear ix (by omega) (by omega) h
      apply mem_filter.mpr
      refine ⟨?_, mem_union_left _ ux, available (by rw [ey]; omega) vy,
        clear xu (by rw [ey]; omega) (by rw [ey]; omega)⟩
      simp [raw,point]
      omega
    · intro x hx y hy eq
      have hx' := (ok x hx).2.1
      have hy' := (ok y hy).2.1
      have e := congrArg Fin.val eq
      simp only [point] at e
      omega
  omega

def jobs (n D L : ℕ) :=
  ((univ : Finset Bool) ×ˢ range (2*n+1)).filter fun j =>
    if j.1 then 3*L < 2*j.2 ∧ 10*j.2 ≤ 11*n
    else 20*j.2 ≤ 11*n ∧ (j.2:ℤ) ∉ forbidden D

lemma jobs_card (n D L : ℕ) : (jobs n D L).card ≤ 4*n+2 := by
  unfold jobs
  apply le_trans (card_filter_le ..)
  simp [card_product]
  omega

lemma job_size (hl : 24 ≤ L) (hn : 1000*L ≤ n) (hd : 100*L ≤ D)
    (j : Job) (hj : j ∈ jobs n D L) :
    L ≤ 24*(candidates n D L j).card := by
  obtain ⟨b,t⟩ := j
  cases b
  · have h := (mem_filter.mp hj).2
    simp only [Bool.false_eq_true, if_false] at h
    have c := diff_count hl hn h.1 h.2
    omega
  · have h := (mem_filter.mp hj).2
    simp only [if_true] at h
    by_cases ht : t < 100*L
    · exact (middle_count hl hn hd h.1 ht).2
    · have c := sum_count (D:=D) hl (le_of_not_gt ht) h.2
      omega

theorem choose_mask (C : ℕ) :
    ∃ L₀ : ℕ, ∀ L D n : ℕ, L₀ ≤ L → 100*L ≤ D → 1000*L ≤ n →
    4*n+2 ≤ C*L^10 →
    ∃ W : Finset (V n), forced n L ⊆ W ∧ W ⊆ forced n L ∪ avail n D L ∧
      Mask.Independent (adj D) W ∧
      ∀ j ∈ jobs n D L, (candidates n D L j).card ≤
        2 * Mask.cost 10 2 2 *
          ((candidates n D L j).filter fun i => i ∈ W ∧ mate j i ∈ W).card := by
  obtain ⟨L₀,h⟩ := Mask.construction_scale 10 C
  refine ⟨L₀+24,?_⟩
  intro L D n hl hd hn hC
  apply h L (by omega) (V n) Job (adj D) (avail n D L) (forced n L)
    (jobs n D L) (candidates n D L) mate
  · exact degree
  · exact symm
  · exact pref_ind (by omega)
  · exact pref_avoid
  · intro j _ a ha b hb e
    exact mate_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 e
  · intro j _ i hi
    obtain ⟨_,u,v,_⟩ := mem_filter.mp hi
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact u
    · rw [mem_singleton.mp hy]; exact v
  · exact fun j _ i hi => pairs_safe (by omega) j i hi
  · exact (jobs_card n D L).trans hC
  · exact job_size (by omega) hn hd

#print axioms choose_mask


/-- Integer counts of ordered pairs. The sums count at target t-e,
with no spurious zero from natural-number truncation if e > t. -/
def sums (W : Finset ℕ) (e t : ℕ) :=
  ((W ×ˢ W).filter fun q => q.1 + q.2 + e = t).card

def diffs (W : Finset ℕ) (t : ℤ) :=
  ((W ×ˢ W).filter fun q => (q.2 : ℤ) - q.1 = t).card

lemma swap (W : Finset ℕ) (t : ℤ) : diffs W (-t) = diffs W t := by
  unfold diffs
  refine card_bij' (fun q _ => (q.2,q.1)) (fun q _ => (q.2,q.1)) ?_ ?_ ?_ ?_
  · intro q h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨h.1.symm, by omega⟩
  · intro q h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨h.1.symm, by omega⟩
  · intros; rfl
  · intros; rfl

def output (W : Finset (V n)) := W.image Fin.val

lemma actual_pairs (W : Finset (V n)) (j : Job) :
    ((candidates n D L j).filter fun i => i ∈ W ∧ mate j i ∈ W).card ≤
      if j.1 then sums (output W) 0 j.2 else diffs (output W) j.2 := by
  rcases j with ⟨b,t⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, diffs, sums]
  · apply card_le_card_of_injOn (fun i => (i.val, (mate (false,t) i).val))
    · intro x hx
      obtain ⟨ha,hx,hy⟩ := mem_filter.mp hx
      have h := (raw_values (mem_filter.mp ha).1).2.2
      simp only [Bool.false_eq_true, if_false] at h
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩, by dsimp; omega⟩
    · intro x _ y _ e; exact Fin.ext (congrArg Prod.fst e)
  · apply card_le_card_of_injOn (fun i => (i.val, (mate (true,t) i).val))
    · intro x hx
      obtain ⟨ha,hx,hy⟩ := mem_filter.mp hx
      have h := (raw_values (mem_filter.mp ha).1).2.2
      simp only [if_true] at h
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩, by dsimp; omega⟩
    · intro x _ y _ e; exact Fin.ext (congrArg Prod.fst e)

lemma forced_output {W : Finset (V n)} (hw : forced n L ⊆ W) (hn : L ≤ n)
    {x : ℕ} (hx : Mask.pref L x) : x ∈ output W := by
  have h : (point n x).val = x := min_eq_left (hx.1.trans hn)
  exact mem_image.mpr ⟨point n x, hw ((pref_iff _).mpr (by rwa [h])), h⟩

lemma small_sums {W : Finset (V n)} (hw : forced n L ⊆ W)
    (hn : L ≤ n) (hl : 24 ≤ L) {t : ℕ} (ht : 2*t ≤ 3*L) :
    t+1 ≤ 48 * (sums (output W) 0 t + sums (output W) 3 t) := by
  obtain ⟨e,he,pairs,hp,p⟩ := Mask.prefix_sums L t hl ht
  have hv : pairs.card ≤ sums (output W) e t := by
    apply card_le_card
    intro q hq
    obtain ⟨ha,hb,heq⟩ := p q hq
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨forced_output hw hn ha,forced_output hw hn hb⟩,heq⟩
  rcases he with rfl|rfl <;> omega

def K : ℕ := 2 * Mask.cost 10 2 2

/-- Simultaneous existence of the two full count estimates (13)-(14).
The hypotheses allow a common upper polynomial bound, and do not
postulate any probabilistic event or any candidate-count estimate. -/
theorem low_mask (C : ℕ) :
    ∃ L₀ : ℕ, ∀ L D n : ℕ, L₀ ≤ L → 100*L ≤ D → 1000*L ≤ n →
    4*n+2 ≤ C*L^10 →
    ∃ W : Finset ℕ, 0 ∈ W ∧ (∀ x ∈ W, 5*x ≤ 4*n) ∧
      (∀ x ∈ W, ∀ y ∈ W, (y:ℤ) - x ∉ forbidden D) ∧
      (∀ t : ℤ, 20*|t| ≤ 11*(n:ℤ) → t ∉ forbidden D →
        n ≤ 5*K*diffs W t) ∧
      (∀ t : ℕ, 10*t ≤ 11*n →
        t+1 ≤ (48+2400*K)*(sums W 0 t + sums W 3 t)) := by
  obtain ⟨L₀,h⟩ := choose_mask C
  refine ⟨L₀+24,?_⟩
  intro L D n hl hd hn hC
  obtain ⟨W,hp,hw,hi,hwc⟩ := h L D n (by omega) hd hn hC
  have sl : 24 ≤ L := by omega
  have kept (j) (hj : j ∈ jobs n D L) :
      (candidates n D L j).card ≤
        K * (if j.1 then sums (output W) 0 j.2 else diffs (output W) j.2) :=
    (hwc j hj).trans (Nat.mul_le_mul_left K (actual_pairs W j))
  refine ⟨output W,forced_output hp (by omega) (by simp [Mask.pref]),?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp (hw hu) with h₁|h₂
    · have h' := ((pref_iff u).mp h₁).1
      omega
    · have h' := (mem_filter.mp (mem_sdiff.mp h₂).1).2
      omega
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hi u hu v ((edge u v).mpr he) hv
  · intro t ht ht'
    have hl' : 20*t.natAbs ≤ 11*n := by
      rw [abs_eq_max_neg] at ht
      omega
    have ok : (t.natAbs:ℤ) ∉ forbidden D := by
      simp only [forbidden, mem_insert, mem_singleton] at ht' ⊢
      omega
    have job : (false,t.natAbs) ∈ jobs n D L := by
      simp [jobs]
      exact ⟨by omega,hl',by simpa using ok⟩
    have a := kept _ job
    simp only [Bool.false_eq_true, if_false] at a
    have e : diffs (output W) (t.natAbs:ℤ) = diffs (output W) t := by
      rcases le_total 0 t with ht0|ht0
      · rw [show (t.natAbs:ℤ) = t by omega]
      · rw [show (t.natAbs:ℤ) = -t by omega,swap]
    rw [e] at a
    rw [mul_assoc]
    exact (diff_count sl hn hl' ok).trans (Nat.mul_le_mul_left 5 a)
  · intro t ht
    by_cases ht0 : 2*t ≤ 3*L
    · exact (small_sums hp (by omega) sl ht0).trans
        (Nat.mul_le_mul_right _ (by omega))
    have job : (true,t) ∈ jobs n D L := by
      simp [jobs]
      omega
    have a := kept _ job
    simp only [if_true] at a
    have c : t+1 ≤ 2400*(candidates n D L (true,t)).card := by
      by_cases low : t < 100*L
      · exact (middle_count sl hn hd (by omega) low).1
      · have u := sum_count (D:=D) sl (le_of_not_gt low) ht
        omega
    apply c.trans
    apply (Nat.mul_le_mul_left 2400 a).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)

#print axioms low_mask

/-- Floor square root via least-number search, without a square-root import. -/
lemma choose_L (D : ℕ) : ∃ L : ℕ, L^2 ≤ D ∧ D < (L+1)^2 := by
  have ex : ∃ t : ℕ, D < (t+1)^2 := ⟨D, by nlinarith⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases e : Nat.find ex with
  | zero => simp
  | succ L =>
    have h := Nat.find_min ex (show L < Nat.find ex by omega)
    exact le_of_not_gt h

lemma scale_data (M L D n : ℕ) (hD : D = 6*M+6) (hn : n = 100*D*M^4)
    (hl : 100 ≤ L) (lo : L^2 ≤ D) (up : D < (L+1)^2) :
    100*L ≤ D ∧ 1000*L ≤ n ∧ 4*n+2 ≤ 409602*L^10 := by
  have ld : 100*L ≤ D := (show 100*L ≤ L^2 by nlinarith).trans lo
  have hp : 1 ≤ M := by omega
  have mp : 1 ≤ M^4 := by simpa using Nat.pow_le_pow_left hp 4
  have lower : 100*D ≤ n := by rw [hn]; simpa using Nat.mul_le_mul_left (100*D) mp
  have top : D ≤ 4*L^2 := by nlinarith
  have scale : n ≤ 102400*L^10 := by
    calc
      n = 100*D*M^4 := hn
      _ ≤ 100*(4*L^2)*(4*L^2)^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ top)
          (Nat.pow_le_pow_left (by omega) 4)
      _ = 102400*L^10 := by ring
  have lpos : 1 ≤ L^10 := by simpa using Nat.pow_le_pow_left (show 1 ≤ L by omega) 10
  omega

/-- The literal parameters of the addendum. No divisibility of M is needed
for this auxiliary step. All sufficiently large M are included. -/
theorem addendum_mask :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    let D := 6*M+6
    let n := 100*D*M^4
    ∃ W : Finset ℕ, 0 ∈ W ∧ (∀ x ∈ W, 5*x ≤ 4*n) ∧
      (∀ x ∈ W, ∀ y ∈ W, (y:ℤ) - x ∉ forbidden D) ∧
      (∀ t : ℤ, 20*|t| ≤ 11*(n:ℤ) → t ∉ forbidden D →
        n ≤ 5*K*diffs W t) ∧
      (∀ t : ℕ, 10*t ≤ 11*n →
        t+1 ≤ (48+2400*K)*(sums W 0 t + sums W 3 t)) := by
  obtain ⟨L₀,h⟩ := low_mask 409602
  refine ⟨(L₀+100)^2,?_⟩
  intro M hM
  let D := 6*M+6
  let n := 100*D*M^4
  obtain ⟨L,lo,up⟩ := choose_L D
  have hlarge : L₀ + 100 ≤ L := by
    by_contra hn
    have op := Nat.pow_le_pow_left (show L+1 ≤ L₀+100 by omega) 2
    unfold D at up
    omega
  obtain ⟨hd,hn,hp⟩ := scale_data M L D n rfl rfl (by omega) lo up
  exact h L D n (by omega) hd hn hp

#print axioms addendum_mask
end LowMask

