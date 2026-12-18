import PathCounting
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b : ℕ}

/-- A strict particle state labels row lengths plus the staircase. Taking
    down a particle deletes the last box in that row. Paths of strict
    states from start are standard Young tableaux in growth order. -/
def grow (f : Wave b) : Wave b :=
  fun a => ∑ i, if StrictAnti (down a i) then f (down a i) else 0

def empty (b : ℕ) : Wave b := fun a => if a = start b then 1 else 0
def count (h : ℕ) : Wave b := run grow (empty b) h

def short (m : ℕ) (a : State b) := ∀ i : Fin b, m ≤ i.val → a i = start b i

/-- Count of growth paths of length h whose shape at time j has at
    most m rows. A path is counted once even for repeated row choices. -/
def pref (m h j : ℕ) : Wave b :=
  run grow (fun y => if short m y then count j y else 0) (h-j)

def coeffRow (m h : ℕ) (a : State b) : ℝ :=
   ∑ j ∈ range (h+1), coeff h j * (pref m h j a / count h a)

lemma bound (n : ℕ) (a : State b) (p : count n a ≠ 0) (k : Fin b) :
    start b k ≤ a k := by
  induction n generalizing a with
  | zero =>
    by_cases h : a = start b
    · rw [h]
    · exact False.elim (p (if_neg h))
  | succ n ih =>
    obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i, if StrictAnti (down a i) then count n (down a i) else 0) ≠ 0 from p)
    split at e
    · have u := ih _ e
      unfold down at u
      split at u <;> omega
    · contradiction

lemma test (m : ℕ) (a : State b) (i : Fin b)
    (le : start b i ≤ down a i i) :
    ((b:ℤ)-m < a i ∧ short m (down a i)) ↔ short m a := by
  simp only [start,down,ite_true] at le
  constructor
  · rintro ⟨big,h⟩ k hk
    have t := h k hk
    unfold down start at t
    unfold start
    split at t
    · next e => subst k; omega
    · omega
  · intro h
    have mi : i.val < m := by
      by_contra! no
      have t := h i no
      unfold start at t;omega
    refine ⟨by omega,?_⟩
    intro k hk
    simpa [down,show i ≠ k by omega] using h k hk

lemma stepAlt (c : ℤ) (j : ℕ) : alternating (run (step c) (seed (b:=b)) j) := by
  induction j with
  | zero => exact seed_alt
  | succ j ih => exact step_alt c _ ih

lemma kept (m j : ℕ) (a : State b) (ha : StrictAnti a) :
    run (step ((b:ℤ)-m)) seed j a = if short m a then count j a else 0 := by
  induction j generalizing a with
  | zero =>
    rw [run,seed_count a ha]
    by_cases e : a = start b
    · subst a
      simp [short,count,run,empty]
    · simp [e,count,run,empty]
  | succ j ih =>
    rw [run,step, show count (j+1) (b:=b) = grow (count j) from rfl,grow,ite_sum_zero]
    refine sum_congr rfl ?_
    intro i _
    by_cases e : StrictAnti (down a i)
    · rw [ih _ e,if_pos e]
      by_cases q : count j (down a i) = 0
      · simp [q]
      have r := test m a i (bound j _ q i)
      rw [←r]
      by_cases h1 : (b:ℤ)-m < a i
      · simp [h1]
      · simp [h1]
    · rw [collision _ (stepAlt _ _) a ha i e,if_neg e]
      simp

lemma free (f g : Wave b) (hf : alternating f) (eq : ∀ x, StrictAnti x → f x = g x)
    (n : ℕ) : alternating (run all f n) ∧
      ∀ a, StrictAnti a → run all f n a = run grow g n a := by
  induction n with
  | zero => exact ⟨hf,eq⟩
  | succ n ih =>
    refine ⟨all_alt _ ih.1,?_⟩
    intro a ha
    rw [run,run,all,grow]
    refine sum_congr rfl ?_
    intro i _
    split
    · next h => exact ih.2 _ h
    · next h => exact collision _ ih.1 a ha i h

theorem path_formula (m h : ℕ) (a : State b) (ha : StrictAnti a) :
    coeffRow m h a = alt (step ((b:ℤ)-m)) seed h a / count h a := by
  rw [coeffRow,alt,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro j _
  rw [div_eq_mul_inv,mul_assoc]
  congr 2
  exact ((free _ _ (stepAlt _ j) (kept m j) (h-j)).2 a ha).symm

theorem high_support (m h : ℕ) (a : State b) (ha : StrictAnti a) (nz : coeffRow m h a ≠ 0) :
    ∀ k : Fin b, b-m ≤ k.val → ∃ i, a i = k.val := by
  rw [path_formula _ _ _ ha,split_alt] at nz
  obtain ⟨s,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul
    (show (∑ s, alt (move s) (piece ((b:ℤ)-m) seed s) h a) * (count h a)⁻¹ ≠ 0 by
      rwa [← div_eq_mul_inv]))
  obtain ⟨x,hx,_,fix⟩ := persist _ _ _ _ _ hn
  by_cases hx' : holds x
  · intro k hk
    obtain ⟨i,hi⟩ := hx' k
    exact ⟨i,(fix i (by omega)).symm.trans hi⟩
  · exact False.elim (hx (if_neg hx'))

end PriorCheck.Walk
