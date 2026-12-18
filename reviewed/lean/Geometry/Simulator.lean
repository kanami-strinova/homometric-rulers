import PairCounts
open Finset
noncomputable section
namespace ThreeLag.Families
variable {S T : R} {d : ℕ}

def links (S : R) := (S ×ˢ S).filter fun q => q.1 < q.2
def touch (q : ℕ × ℕ) (i : ℕ) := i=q.1 ∨ i=q.2
instance (q : ℕ × ℕ) (i : ℕ) : Decidable (touch q i) := by unfold touch; infer_instance

theorem link_count (T : R) : 2 * (links T).card = T.card * (T.card-1) := by
  let full := (T ×ˢ T).filter fun q => q.1 ≠ q.2
  let back := (T ×ˢ T).filter fun q => q.1 > q.2
  have h : (links T).card = back.card := by
    refine card_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ ?_ ?_
    · intro q h; obtain ⟨w,l⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp w).2,(mem_product.mp w).1⟩,l⟩
    · intro q h; obtain ⟨w,l⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp w).2,(mem_product.mp w).1⟩,l⟩
    · intros; rfl
    · intros; rfl
  have e : (links T).card + back.card = full.card := by
    rw [←card_union_of_disjoint (by
      rw [disjoint_left]; intro q h1 h2
      have := (mem_filter.mp h1).2
      have hq := (mem_filter.mp h2).2; omega)]
    congr 1
    ext q
    simp only [links,full,back,mem_union,mem_filter]
    constructor
    · rintro (⟨a,b⟩|⟨a,b⟩) <;> exact ⟨a,by omega⟩
    · rintro ⟨a,b⟩; rcases lt_or_gt_of_ne b with l|l
      · exact .inl ⟨a,l⟩
      · exact .inr ⟨a,l⟩
  have fd : full.card = T.card * (T.card-1) := by
    have sep := filter_card_add_filter_neg_card_eq_card (s:=T ×ˢ T) (fun q => q.1 = q.2)
    have eq : ((T ×ˢ T).filter (fun q => q.1=q.2)).card = T.card := by
      refine card_bij' (fun q _ => q.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_
      · intro q h; exact (mem_product.mp (mem_filter.mp h).1).1
      · intro x hx; simp [hx]
      · intro q h; exact Prod.ext rfl (mem_filter.mp h).2
      · intros; rfl
    rw [eq,card_product] at sep
    rw [Nat.mul_sub,Nat.mul_one]
    change T.card + full.card = _ at sep
    omega
  omega


theorem touches {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) :
    ((links T).filter (fun q => touch q i ∧ touch q j)).card =
      if i=j then T.card-1 else 1 := by
  split
  next eq =>
    subst j
    rw [←card_erase_of_mem hi]
    refine card_bij' (fun q _ => if i=q.1 then q.2 else q.1) (fun x _ => (min i x,max i x)) ?_ ?_ ?_ ?_
    · rintro ⟨u,v⟩ h
      simp only [links,touch,mem_filter,mem_product] at h
      simp only [mem_erase]; split
      · exact ⟨by omega,h.1.1.2⟩
      · exact ⟨by omega,h.1.1.1⟩
    · intro x hx
      obtain ⟨ne,m⟩ := mem_erase.mp hx
      rcases lt_or_gt_of_ne ne with l|l
      · simp [links,touch,min_eq_right l.le,max_eq_left l.le,hi,m,l]
      · simp [links,touch,min_eq_left l.le,max_eq_right l.le,hi,m,l]
    · rintro ⟨u,v⟩ h
      simp only [links,touch,mem_filter,mem_product] at h
      apply Prod.ext <;> simp only <;> split <;> omega
    · intro x hx
      have := (mem_erase.mp hx).1
      simp only; split <;> omega
  next ne =>
    rw [show (links T).filter (fun q => touch q i ∧ touch q j) = {(min i j,max i j)} by
      ext ⟨x,y⟩
      simp only [links,touch,mem_filter,mem_product,mem_singleton,Prod.mk.injEq]
      constructor
      · intro h; omega
      · rintro ⟨rfl,rfl⟩
        rcases lt_or_gt_of_ne ne with l|l
        · simp [min_eq_left l.le,max_eq_right l.le,hi,hj,l]
        · simp [min_eq_right l.le,max_eq_left l.le,hi,hj,l]]
    simp


lemma choose_pair (ns : Normal S d) (nt : Normal T d) (eq : Homo S T d)
    (q : ℕ × ℕ) (hq : q ∈ links T) :
    ∃ a ∈ S, a + (q.2-q.1) ∈ S := by
  obtain ⟨m,lt⟩ := mem_filter.mp hq
  obtain ⟨ha,hb⟩ := mem_product.mp m
  let k := q.2-q.1
  have hid : q.1+k=q.2 := by unfold k; omega
  have lim : k ≤ d := (Nat.sub_le ..).trans (nt.2.2 _ hb)
  by_contra! bad
  have z : count S d k = 0 := by
    rw [pairs ns]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg ?_
    intro h
    exact bad i hi (h.symm ▸ hj)
  rw [eq k lim,pairs nt] at z
  have nn (i : ℕ) : 0 ≤ ∑ j ∈ T, if i+k=j then (1:ℤ) else 0 :=
    sum_nonneg fun j _ => by split <;> norm_num
  have p : (0:ℤ) < ∑ i ∈ T, ∑ j ∈ T, if i+k=j then (1:ℤ) else 0 := by
    apply sum_pos' (fun i _ => nn i)
    exact ⟨q.1,ha,by rw [sum_ite_eq,hid,if_pos hb]; norm_num⟩
  omega

def readAt (u : ℕ × ℕ → ℕ) (q : ℕ × ℕ) (i : ℕ) := u q + (i-q.1)

lemma read_dist (u : ℕ × ℕ → ℕ) {q : ℕ × ℕ} (hq : q ∈ links T)
    {i j : ℕ} (hi : touch q i) (hj : touch q j) :
    dist (readAt u q i) (readAt u q j) = dist i j := by
  have := (mem_filter.mp hq).2
  unfold touch at hi hj
  unfold dist readAt
  omega

/-- Q contribution of independent source samples indexed by the edges.
The independent diagonal correction is added separately. -/
def simulated (T : R) (u : ℕ × ℕ → ℕ) (c : ℝ) (t : ℕ → ℝ) (i j : ℕ) :=
  (∑ q ∈ links T, if touch q i ∧ touch q j then
    c*t (dist (readAt u q i) (readAt u q j)) else 0) +
    if i=j then t 0 * (1-((T.card-1:ℕ):ℝ)*c) else 0


theorem independent_edges (ns : Normal S d) (nt : Normal T d) (hm : Homo S T d) :
    ∃ u, (∀ q ∈ links T, ∀ i, touch q i → readAt u q i ∈ S) ∧
      2*(links T).card = T.card*(T.card-1) ∧
      ∀ (c : ℝ) (t : ℕ → ℝ), 0 ≤ c → ((T.card-1:ℕ):ℝ)*c ≤ 1 → 0 ≤ t 0 →
        0 ≤ t 0 * (1-((T.card-1:ℕ):ℝ)*c) ∧
        ∀ i ∈ T, ∀ j ∈ T, simulated T u c t i j =
          if i=j then t 0 else c*t (dist i j) := by
  have all : ∀ q, ∃ a, q ∈ links T → a ∈ S ∧ a+(q.2-q.1) ∈ S := by
    intro q
    by_cases h : q ∈ links T
    · obtain ⟨a,h1,h2⟩ := choose_pair ns nt hm q h
      exact ⟨a,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,fun m => (h m).elim⟩
  choose u hu using all
  refine ⟨u,?_,link_count T,?_⟩
  · intro q hq i hi
    rcases hi with h|h
    · simpa [readAt,h] using (hu q hq).1
    · rw [h]; exact (hu q hq).2
  intro c t _ b c0
  refine ⟨mul_nonneg c0 (sub_nonneg.mpr b),?_⟩
  intro i hi j hj
  unfold simulated
  rw [←sum_filter]
  have f : ∀ q ∈ (links T).filter (fun q => touch q i ∧ touch q j),
      c * t (dist (readAt u q i) (readAt u q j)) = c * t (dist i j) := by
    intro q hq
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hq
    rw [read_dist u h1 h2 h3]
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul,touches hi hj]
  by_cases h : i=j
  · subst j; simp [dist];ring
  · simp [h]

#print axioms touches
#print axioms link_count
#print axioms choose_pair
#print axioms independent_edges
end ThreeLag.Families
