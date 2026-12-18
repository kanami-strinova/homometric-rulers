import Separation
open Finset
namespace ThreeLag.Nine

def A : Finset ℕ := {0,1,2,3,5,6,8,10,13}
def B : Finset ℕ := {0,1,3,4,5,6,8,11,13}

def p (h : ℕ) (i : ℕ) : ℕ :=
  match h with
  | 1 => ([3,4,5,6,0,0,1,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | 2 => ([11,1,13,3,0,5,4,0,6,0,8,0,0,0] : List ℕ)[i]?.getD 0
  | 3 => ([0,13,5,3,0,8,6,0,11,0,1,0,0,4] : List ℕ)[i]?.getD 0
  | 4 => ([3,1,0,6,0,5,4,0,11,0,8,0,0,13] : List ℕ)[i]?.getD 0
  | 5 => ([1,0,4,3,0,6,5,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | 6 => ([0,1,5,3,0,4,6,0,11,0,8,0,0,13] : List ℕ)[i]?.getD 0
  | 7 => ([0,1,3,4,0,5,6,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | 8 => ([0,1,3,4,0,5,6,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | 9 => ([0,4,1,3,0,5,6,0,8,0,13,0,0,11] : List ℕ)[i]?.getD 0
  | 10 => ([1,0,4,3,0,5,6,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | 11 => ([1,3,0,4,0,5,6,0,8,0,13,0,0,11] : List ℕ)[i]?.getD 0
  | 12 => ([0,1,3,4,0,5,6,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | 13 => ([0,1,3,4,0,5,6,0,8,0,11,0,0,13] : List ℕ)[i]?.getD 0
  | _ => 0

def r (h : ℕ) (i : ℕ) : ℕ :=
  match h with
  | 1 => ([5,6,0,0,1,2,3,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | 2 => ([13,1,0,3,6,5,8,0,10,0,0,0,0,2] : List ℕ)[i]?.getD 0
  | 3 => ([0,10,0,3,13,2,6,0,5,0,0,8,0,1] : List ℕ)[i]?.getD 0
  | 4 => ([2,1,0,0,6,5,3,0,10,0,0,8,0,13] : List ℕ)[i]?.getD 0
  | 5 => ([1,0,0,3,2,6,5,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | 6 => ([0,1,0,3,5,2,6,0,10,0,0,8,0,13] : List ℕ)[i]?.getD 0
  | 7 => ([0,1,0,2,3,5,6,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | 8 => ([0,1,0,2,3,5,6,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | 9 => ([0,2,0,3,1,5,6,0,8,0,0,13,0,10] : List ℕ)[i]?.getD 0
  | 10 => ([1,0,0,3,2,5,6,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | 11 => ([2,0,0,1,3,5,6,0,8,0,0,13,0,10] : List ℕ)[i]?.getD 0
  | 12 => ([0,1,0,2,3,5,6,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | 13 => ([0,1,0,2,3,5,6,0,8,0,0,10,0,13] : List ℕ)[i]?.getD 0
  | _ => 0


def Edge (h i j : ℕ) : Prop := i+h = j ∨ j+h = i
instance (h i j : ℕ) : Decidable (Edge h i j) := by unfold Edge; infer_instance

def Test (h : ℕ) : Prop :=
  (∀ i ∈ A, p h i ∈ B ∧ r h (p h i) = i) ∧
  (∀ i ∈ B, r h i ∈ A ∧ p h (r h i) = i) ∧
  (∀ i ∈ A, ∀ j ∈ A, Edge h i j ↔ Edge h (p h i) (p h j))

instance (h : ℕ) : Decidable (Test h) := by unfold Test; infer_instance

set_option maxHeartbeats 2200000 in
theorem all_tests : ∀ h ∈ range 14, h ≠ 0 → Test h := by decide +kernel

theorem normal : Normal A 13 ∧ Normal B 13 := by unfold Normal; decide +kernel

set_option maxHeartbeats 1800000 in
theorem counts : ∀ h ∈ range 14, count A 13 h = count B 13 h ∧ 0 < count A 13 h := by
  decide +kernel

theorem hom : Homo A B 13 := fun h hh => (counts h (mem_range.mpr (by omega))).1

theorem nc : ¬ Congruent A B 13 := by
  rintro (e|e)
  · have m := e 2 (by decide)
    exact (by decide : mark A 2 ≠ mark B 2) m
  · have m := e 12 (by decide)
    exact (by decide : mark A 12 ≠ mark B (13-12)) m

theorem both : Separates A B 13 (1/32) ∧ Separates B A 13 (1/32) :=
  two_way normal.1 normal.2 hom nc

noncomputable def entry (h : ℕ) (a b : ℝ) (i j : ℕ) :=
  if i = j then a else if Edge h i j then b else 0

noncomputable def quadratic (S : Finset ℕ) (h : ℕ) (a b : ℝ) (x : ℕ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, entry h a b i j * x i * x j

lemma transport {h : ℕ} (t : Test h) (a b : ℝ) (x : ℕ → ℝ) :
    quadratic A h a b (x ∘ p h) = quadratic B h a b x := by
  have sum_transport (f : ℕ → ℝ) :
      ∑ i ∈ A, f (p h i) = ∑ i ∈ B, f i :=
    sum_nbij' (p h) (r h) (fun i hi => (t.1 i hi).1)
      (fun i hi => (t.2.1 i hi).1) (fun i hi => (t.1 i hi).2)
      (fun i hi => (t.2.1 i hi).2) (fun _ _ => rfl)
  unfold quadratic
  rw [← sum_transport]
  apply sum_congr rfl
  intro i hi
  rw [← sum_transport]
  apply sum_congr rfl
  intro j hj
  have inj : i = j ↔ p h i = p h j := by
    refine ⟨congrArg _,fun e => ?_⟩
    have eq := congrArg (r h) e
    rwa [(t.1 i hi).2,(t.1 j hj).2] at eq
  simp only [entry,inj,t.2.2 i hi j hj,Function.comp_apply]

/-- For each individual positive lag and arbitrary diagonal and edge weights,
semidefinite positivity holds simultaneously on the two rulers. -/
theorem one_lag_equivalent (h : ℕ) (hh : 0 < h) (hd : h ≤ 13) (a b : ℝ) :
    (∀ x, 0 ≤ quadratic A h a b x) ↔ (∀ x, 0 ≤ quadratic B h a b x) := by
  have t := all_tests h (mem_range.mpr (by omega)) (by omega)
  constructor
  · intro H x
    rw [← transport t]
    exact H _
  · intro H x
    have bound := H (x ∘ r h)
    rw [← transport t] at bound
    have eq : quadratic A h a b ((x ∘ r h) ∘ p h) = quadratic A h a b x := by
      unfold quadratic
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp only [Function.comp_apply,(t.1 i hi).2,(t.1 j hj).2]
    rw [eq] at bound
    exact bound

/-- A complete, noncongruent homometric pair that admits strict three-lag
separation in both directions but no diagonal-plus-one-lag test. -/
theorem sharp_support :
    (Normal A 13 ∧ Normal B 13) ∧ Homo A B 13 ∧ ¬Congruent A B 13 ∧
    (∀ h ≤ 13, 0 < count A 13 h ∧ 0 < count B 13 h) ∧
    (Separates A B 13 (1/32) ∧ Separates B A 13 (1/32)) ∧
    (∀ h, 0 < h → h ≤ 13 → ∀ a b,
      (∀ x, 0 ≤ quadratic A h a b x) ↔ (∀ x, 0 ≤ quadratic B h a b x)) := by
  refine ⟨normal,hom,nc,?_,both,one_lag_equivalent⟩
  intro h hh
  rw [← hom h hh]
  exact ⟨(counts h (mem_range.mpr (by omega))).2,(counts h (mem_range.mpr (by omega))).2⟩

#print axioms one_lag_equivalent
#print axioms sharp_support
#print axioms both
#print axioms all_tests
end ThreeLag.Nine
