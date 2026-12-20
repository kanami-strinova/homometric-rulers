import WeightedDiagram
open Finset Classical
noncomputable section
namespace PriorCheck.Branch

variable {b n : ℕ}

/-- Letters are indexed from zero. Positions in one row go from right to left. -/
def hits (w : ℕ → ℕ) (q u : ℕ) := ((range q).filter fun v => w v = u).card

def beforeRow (d : Fin b → ℕ) (w : Fin b → ℕ → ℕ) (i : Fin b) (u : ℕ) :=
  ∑ v, if v < i then hits (w v) (d v) u else 0

/-- Only the weakly ordered rows and lattice reading word of the
    Littlewood–Richardson filling are needed here. The column condition
    is unnecessary for the inequality. -/
structure Word (d : Fin b → ℕ) (m : ℕ) where
  letter : Fin b → ℕ → ℕ
  alphabet : ℕ
  bounded : ∀ i, ∀ c < d i, letter i c < alphabet
  rows : ∀ i, ∀ c t, c ≤ t → t < d i → letter i t ≤ letter i c
  lattice : ∀ i, ∀ q ≤ d i, ∀ u,
    beforeRow d letter i (u+1) + hits (letter i) q (u+1) ≤
      beforeRow d letter i u + hits (letter i) q u
  first : (∑ i, hits (letter i) (d i) 0) ≤ m

lemma hits_sum (w : ℕ → ℕ) (d M : ℕ) (bd : ∀ i < d, w i < M) :
    (∑ u ∈ range M, hits w d u) = d := by
  have e (u : ℕ) : hits w d u = ∑ v ∈ range d, if w v = u then 1 else 0 := by
    simp [hits]
  simp only [e]
  rw [sum_comm]
  simp only [sum_ite_eq]
  have eq : (∑ i ∈ range d, if w i ∈ range M then 1 else 0) = ∑ _ ∈ range d, (1:ℕ) :=
    sum_congr rfl fun i hi => if_pos (mem_range.mpr (bd i (mem_range.mp hi)))
  simpa using eq

lemma stop_word (w : ℕ → ℕ) (d u : ℕ) (h : ∀ c t, c ≤ t → t < d → w t ≤ w c) :
    ∃ q ≤ d, hits w q u = 0 ∧ hits w q (u+1) = hits w d (u+1) := by
  let bad := insert d ((range d).filter fun c => w c ≤ u)
  have ne : bad.Nonempty := insert_nonempty ..
  let q := bad.min' ne
  have hm : q ∈ bad := min'_mem _ _
  have hq : q ≤ d := min'_le bad d (mem_insert_self ..)
  refine ⟨q,hq,?_,?_⟩
  · have emp : ((range q).filter fun i => w i = u) = ∅ := by
      ext i
      refine iff_of_false ?_ (by simp)
      intro hi
      obtain ⟨lt,hv⟩ := mem_filter.mp hi
      have := mem_range.mp lt
      exact (not_le_of_gt this) (min'_le bad i (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_range.mpr (this.trans_le hq),hv.le⟩)))
    rw [hits,emp,card_empty]
  · unfold hits
    congr 1
    ext i
    simp only [mem_filter,mem_range]
    refine ⟨fun a => ⟨a.1.trans_le hq,a.2⟩,fun a => ⟨?_,a.2⟩⟩
    apply Nat.lt_of_not_ge
    intro ge
    have hi := h q i ge a.1
    rcases mem_insert.mp hm with eq|mem
    · omega
    · have := (mem_filter.mp mem).2;omega

variable {d : Fin b → ℕ} {m : ℕ}

lemma count_next (w : Word d m) (i : Fin b) (u : ℕ) :
    beforeRow d w.letter i (u+1) + hits (w.letter i) (d i) (u+1) ≤
      beforeRow d w.letter i u := by
  obtain ⟨q,hq,h₀,h₁⟩ := stop_word _ _ u (w.rows i)
  have h := w.lattice i q hq u
  rwa [h₀,h₁,add_zero] at h

theorem row_size (w : Word d m) (i : Fin b) : d i ≤ m := by
  let h := hits (w.letter i) (d i)
  let p := beforeRow d w.letter i
  have tel (k : ℕ) : p k + ∑ u ∈ range (k+1), h u ≤ p 0 + h 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have nxt : p (k+1) + h (k+1) ≤ p k := count_next w i k
      rw [sum_range_succ _ (k+1),Nat.add_comm _ (h (k+1)),←Nat.add_assoc]
      exact (Nat.add_le_add_right nxt _).trans ih
  have hh : d i ≤ p 0 + h 0 := by
    have e := tel w.alphabet
    have f : (∑ u ∈ range (w.alphabet+1), h u) = d i :=
      hits_sum _ _ _ (fun c hc => Nat.lt_succ_of_lt (w.bounded i c hc))
    omega
  apply hh.trans
  refine le_trans ?_ w.first
  change (∑ v, if v < i then hits (w.letter v) (d v) 0 else 0) + hits (w.letter i) (d i) 0 ≤ _
  rw [← Fintype.sum_ite_eq' i (fun v => hits (w.letter v) (d v) 0),←sum_add_distrib]
  apply sum_le_sum
  intro v _
  split_ifs <;> subst_vars <;> omega

#print axioms row_size
end PriorCheck.Branch