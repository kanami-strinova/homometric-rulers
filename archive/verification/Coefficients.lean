import Pairing
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

def fixedPart (D S : Marks) (z : ℝ) :=
  ∑ h ∈ H D, m D h * base S h z / m S h ^ 2
def linear (D S : Marks) :=
  ∑ h ∈ H D, m D h * (2 * X h * N S h 1) / m S h ^ 2
def quad (D S : Marks) :=
  ∑ h ∈ H D, m D h * (2 * N S h 2) / m S h ^ 2

theorem poly (D S : Marks) (z : ℝ) :
    L D S z = fixedPart D S z + z * linear D S + z^2 * quad D S := by
  unfold L fixedPart linear quad
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [expand]
  ring

lemma base_eq (hom : Homo A B) (D : Marks) (z : ℝ) :
    fixedPart D A z = fixedPart D B z := by
  unfold fixedPart base
  apply sum_congr rfl
  intro h _
  rw [hom h,hom 2]

lemma indnn (p : Prop) [Decidable p] : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma base_ge (S : Marks) (h : ℤ) (z : ℝ) : m S h ≤ base S h z := by
  have a : 0 ≤ O h := indnn _
  have b : 0 ≤ Y h := indnn _
  have e := mnn S 2
  have f := mnn S h
  unfold base
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma fixed_ge (c : Complete D S) (z : ℝ) : W D S ≤ fixedPart D S z := by
  apply sum_le_sum
  intro i hi
  have u := c.2 i hi
  calc
    _ = m D i * m S i / m S i ^ 2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (base_ge S i z) (mnn ..)) (sq_nonneg _)

lemma quad_bounds (c : Complete D S) : 0 ≤ quad D S ∧ quad D S ≤ 2 * W D S := by
  constructor
  · apply sum_nonneg
    intro i _
    have a := mnn D i
    have b := Nnn S i 2
    positivity
  unfold W
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have u := c.2 i hi
  calc
    _ ≤ m D i * (2 * m S i) / m S i ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Nle S i 2) (by norm_num)) (mnn ..)) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- At least the largest start cannot have a successor. -/
lemma triples (p : 0 < m S h) : 4 * N S h 1 ≤ m S h ^ 2 := by
  have l : N S h 1 + 1 ≤ m S h :=
    mstrict (S:=P S h) (t:=1) (by decide) p
  nlinarith [sq_nonneg (m S h - 2)]

lemma linear_bounds (c : Complete D S) (dp : 1 ≤ size D) :
    0 ≤ linear D S ∧ linear D S ≤ size D - 1 := by
  have l : 0 ≤ linear D S := by
    apply sum_nonneg
    intro h _
    have a := mnn D h
    have b := Nnn S h 1
    have q : 0 ≤ X h := indnn _
    positivity
  refine ⟨l,?_⟩
  let g := fun h => m D h * (2 * X h * N S h 1) / m S h ^ 2
  have sub : ∑ h ∈ H D, g h = ∑ h ∈ (H D ∩ ({1,-1} : Marks)), g h := by
    symm
    apply sum_subset inter_subset_left
    intro h hh e
    have n : ¬(h=1 ∨ h= -1) := by simpa [hh] using e
    simp [g,X,ind,n]
  change ∑ h ∈ H D, g h ≤ _
  rw [sub]
  have u : ∀ h ∈ H D ∩ ({1,-1} : Marks), g h ≤ (size D - 1)/2 := by
    intro h hh
    obtain ⟨w,b⟩ := mem_inter.mp hh
    have a : h=1 ∨ h= -1 := by simpa using b
    have t := c.2 h w
    have ne : h ≠ 0 := by omega
    have small := mstrict (S:=D) ne (by linarith)
    unfold g
    rw [show X h = 1 from if_pos a]
    apply (div_le_iff₀ (pow_pos t 2)).mpr
    have f := mul_le_mul_of_nonneg_left (triples t) (mnn D h)
    have e := mul_le_mul_of_nonneg_right small (sq_nonneg (m S h))
    nlinarith only [f,e]
  have cnt : ((H D ∩ ({1,-1} : Marks)).card : ℝ) ≤ 2 := by
    have u := card_le_card (show H D ∩ ({1,-1} : Marks) ⊆ {1,-1} from inter_subset_right)
    rw [card_pair (by decide : (1:ℤ) ≠ -1)] at u
    exact_mod_cast u
  have e := sum_le_sum u
  rw [sum_const,nsmul_eq_mul] at e
  exact le_trans e (by nlinarith)
#print axioms linear_bounds
end Ruler

