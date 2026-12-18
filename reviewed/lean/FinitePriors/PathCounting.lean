import PathSign
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

def start (b : ℕ) : State b := fun i => (b:ℤ) - i.val - 1

lemma startStrict : StrictAnti (start b) := by
  intro i j hij; unfold start; omega

lemma index_eq (g : Fin b → Fin b) (mono : StrictMono g) : g = id := by
  cases b with
  | zero => exact funext fun x => Fin.elim0 x
  | succ n =>
  have lower (i : Fin (n+1)) : i ≤ g i := by
    induction i using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih => have := mono (Fin.castSucc_lt_succ i); have eq : i.succ.val = i.castSucc.val + 1 := rfl; omega
  have upper (i : Fin (n+1)) : g i ≤ i := by
    induction i using Fin.reverseInduction with
    | last => exact Fin.le_last _
    | cast i ih => have := mono (Fin.castSucc_lt_succ i); have eq : i.succ.val = i.castSucc.val + 1 := rfl; omega
  exact funext fun i => le_antisymm (upper i) (lower i)

lemma seed_count (a : State b) (ha : StrictAnti a) :
    seed a = if a = start b then 1 else 0 := by
  have hi : holds a ↔ a = start b := by
    constructor
    · intro e
      have he (k : Fin b) : ∃ i, a i = start b k := by
        obtain ⟨i,hi⟩ := e ⟨b-1-k.val,by omega⟩
        refine ⟨i,?_⟩
        rw [hi]; unfold start; simp; omega
      choose g hg using he
      have gm : StrictMono g := by
        intro i j ij
        have t := startStrict ij
        rw [←hg i,←hg j] at t
        exact lt_of_not_ge fun h => not_le.mpr t (ha.antitone h)
      rw [index_eq g gm] at hg
      exact funext hg
    · rintro rfl k
      refine ⟨⟨b-1-k.val,by omega⟩,?_⟩
      unfold start; simp;omega
  unfold seed
  rw [hi]
  congr 1
  exact prod_eq_one fun i _ => prod_eq_one fun j _ => by
    unfold block
    split
    · next h => simp [unitSign,(ha h).ne',not_lt.mpr (ha h).le]
    · rfl

lemma down_swap (a : State b) (p : Equiv.Perm (Fin b)) (k : Fin b) :
    down (a ∘ p) k = down a (p k) ∘ p := by
  ext z; simp [down]

lemma all_alt (f : Wave b) (h : alternating f) : alternating (all f) := by
  intro i j a x
  unfold all
  rw [←sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.swap i j)
  intro k
  rw [down_swap,h i j a]

lemma step_alt (c : ℤ) (f : Wave b) (h : alternating f) : alternating (step c f) := by
  intro i j a x
  unfold step
  rw [←sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.swap i j)
  intro k
  rw [down_swap,h i j a,Function.comp_apply]
  split <;> simp

lemma collision (f : Wave b) (h : alternating f) (a : State b) (ha : StrictAnti a)
    (i : Fin b) (e : ¬ StrictAnti (down a i)) : f (down a i) = 0 := by
  unfold StrictAnti at e
  push_neg at e
  obtain ⟨x,y,hxy,hbad⟩ := e
  have t := ha hxy
  unfold down at hbad
  have xi : i = x := by split_ifs at hbad <;> omega
  subst x
  have eq : a i = a y + 1 := by split_ifs at hbad <;> omega
  have adj : consecutive i y := by
    refine ⟨hxy,?_⟩
    intro k ik ky
    have := ha ik; have := ha ky;omega
  have eq' : down a i i = down a i y := by simp [down,hxy.ne,eq]
  have swap : down a i ∘ Equiv.swap i y = down a i := by
    ext k
    by_cases e : k = i
    · subst k; simp [eq']
    by_cases d : k = y
    · subst k; simp [eq']
    simp [Equiv.swap_apply_of_ne_of_ne e d]
  have z := h i y adj (down a i)
  rw [swap] at z;linarith

end PriorCheck.Walk
