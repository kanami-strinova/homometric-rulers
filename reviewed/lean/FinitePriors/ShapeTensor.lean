import ShapeGrowth
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I J : Type} [Fintype I] [Fintype J]

def energy (y : I → ℝ) := ∑ i, (y i)^2
def massSq (A : I → J → ℝ) := ∑ i, energy (A i)
def contract (A : I → J → ℝ) (x : J → ℝ) := fun i => ∑ j, A i j * x j
def orthogonal (P : (I → J → ℝ) → I → J → ℝ) :=
  ∀ A, (∑ i, ∑ j, P A i j * (A i j - P A i j)) = 0
def finalOrthogonal (P : (I → ℝ) → I → ℝ) :=
  ∀ y, (∑ i, P y i * (y i - P y i)) = 0

lemma energy_nn (y : I → ℝ) : 0 ≤ energy y := sum_nonneg fun _ _ => sq_nonneg _
lemma massSq_nn (A : I → J → ℝ) : 0 ≤ massSq A := sum_nonneg fun _ _ => energy_nn _

lemma pythagoras (y z : I → ℝ) :
    energy y = energy z + energy (fun i => y i-z i) + 2 * (∑ i, z i * (y i-z i)) := by
  unfold energy
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma final_le {P : (I → ℝ) → I → ℝ} (hp : finalOrthogonal P) (y : I → ℝ) :
    energy (P y) ≤ energy y := by
  have e := pythagoras y (P y)
  rw [hp y,mul_zero,add_zero] at e
  exact e.symm ▸ le_add_of_nonneg_right (energy_nn _)

lemma project_le {P : (I → J → ℝ) → I → J → ℝ} (hp : orthogonal P)
    (A : I → J → ℝ) : massSq (P A) ≤ massSq A := by
  have e := sum_congr (s₁:=univ) rfl (fun i _ => pythagoras (A i) (P A i))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,hp A,mul_zero,add_zero] at e
  unfold massSq
  rw [e]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => energy_nn _)

theorem contraction (A : I → J → ℝ) (x : J → ℝ) :
    energy (contract A x) ≤ massSq A * energy x := by
  unfold massSq
  rw [sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) x

def block (c : ℝ) (A : I → J → ℝ) (x : J → ℝ)
    (P : (I → J → ℝ) → I → J → ℝ) (Q : (I → ℝ) → I → ℝ) :=
  fun i => c * Q (contract (P A) x) i

theorem tensor {c U V : ℝ} {A : I → J → ℝ} {x : J → ℝ}
    {P : (I → J → ℝ) → I → J → ℝ} {Q : (I → ℝ) → I → ℝ}
    (hp : orthogonal P) (hq : finalOrthogonal Q)
    (hA : massSq A ≤ U) (hx : energy x ≤ V) :
    energy (block c A x P Q) ≤ c^2 * (U*V) := by
  have e : energy (block c A x P Q) = c^2 * energy (Q (contract (P A) x)) := by
    simp only [energy,block,mul_pow,mul_sum]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (final_le hq _).trans ((contraction _ _).trans
    (mul_le_mul ((project_le hp A).trans hA) hx (energy_nn x) ((massSq_nn A).trans hA)))

#print axioms tensor
end PriorCheck.Shape
