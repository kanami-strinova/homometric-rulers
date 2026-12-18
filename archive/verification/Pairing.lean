import Geometry
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

/-- The finite Gaussian pairing formula. No probabilistic axioms are used. -/
def corr (z : ℝ) (t : ℤ) : ℝ :=
  if t=0 then 1 else if t=2 ∨ t= -2 then z else 0

def kernel (z : ℝ) (h t : ℤ) : ℝ :=
  corr z t ^ 2 + corr z (t+h) * corr z (t-h)

def raw (S : Marks) (h : ℤ) (z : ℝ) :=
  ∑ p ∈ (P S h) ×ˢ (P S h), kernel z h (gap p)

def L (D S : Marks) (z : ℝ) := ∑ h ∈ H D, m D h * raw S h z / (m S h)^2

def one (u t : ℤ) : ℝ := if t=u then 1 else 0
def both (u t : ℤ) := one u t + one (-u) t
def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

def X (h : ℤ) := ind (h = 1 ∨ h = -1)
def Y (h : ℤ) := ind (h = 2 ∨ h = -2)
def O (h : ℤ) := ind (h = 0)

lemma corr_sq (z : ℝ) (t : ℤ) :
    corr z t ^ 2 = one 0 t + z^2 * both 2 t := by
  unfold corr both one
  split_ifs <;> first | omega | ring

set_option maxHeartbeats 700000 in
lemma pair_cross (z : ℝ) (h t : ℤ) :
    corr z (t+h) * corr z (t-h) =
    O h * (one 0 t + z^2 * both 2 t) +
    Y h * (z^2 * one 0 t) + X h * (z * both 1 t) := by
  by_cases hz : h=0
  · subst h
    simp only [add_zero,sub_zero,←sq,corr_sq]
    norm_num [O,Y,X,ind]
  have he : O h = 0 := if_neg hz
  rw [he,zero_mul,zero_add]
  by_cases hy : h=2 ∨ h= -2
  · rw [show Y h = 1 from if_pos hy,show X h = 0 from if_neg (by omega : ¬(h=1 ∨ h= -1))]
    simp only [one_mul,zero_mul,add_zero]
    unfold corr one
    split_ifs <;> first | omega | ring
  rw [show Y h = 0 from if_neg hy,zero_mul,zero_add]
  by_cases hx : h=1 ∨ h= -1
  · rw [show X h = 1 from if_pos hx,one_mul]
    unfold corr both one
    split_ifs <;> first | omega | ring
  rw [show X h = 0 from if_neg hx,zero_mul]
  unfold corr
  split_ifs <;> first | omega | ring

lemma sum_one (S : Marks) (t : ℤ) :
    (∑ p ∈ S ×ˢ S, one t (gap p)) = m S t := by
  simp only [one,sum_boole,fiber,m]
lemma sum_both (S : Marks) (t : ℤ) :
    (∑ p ∈ S ×ˢ S, both t (gap p)) = 2 * m S t := by
  simp only [both,sum_add_distrib,sum_one,meven,two_mul]

def base (S : Marks) (h : ℤ) (z : ℝ) :=
  m S h + O h * (m S h + z^2 * (2 * m S 2)) + Y h * (z^2 * m S h)

theorem expand (S : Marks) (h : ℤ) (z : ℝ) :
    raw S h z = base S h z + 2 * z^2 * N S h 2 + 2 * X h * z * N S h 1 := by
  unfold raw
  simp only [kernel,corr_sq,pair_cross,sum_add_distrib,← Finset.mul_sum,sum_one,sum_both,mzero]
  have e : O h * m (P S h) 2 = O h * m S 2 := by
    by_cases u : h=0
    · rw [u,Pzero]
    · simp [O,ind,u]
  unfold base N
  change m S h + z ^ 2 * (2 * m (P S h) 2) +
    (O h * (m S h + z ^ 2 * (2 * m (P S h) 2)) + Y h * (z ^ 2 * m S h) +
      X h * (z * (2 * m (P S h) 1))) = _
  nlinarith only [congrArg (fun y => 2*z^2*y) e]

#print axioms expand
end Ruler

