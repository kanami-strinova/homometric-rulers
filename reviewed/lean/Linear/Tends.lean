import GaussianExpectation
open Finset Classical
noncomputable section
namespace LinearCode.Gauss.Approx

def Tends (f : ℕ → ℝ) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n - v| ≤ C * ((n:ℝ)+1)⁻¹

namespace Tends
variable {f g : ℕ → ℝ} {x y : ℝ}
theorem const (v : ℝ) : Tends (fun _ => v) v := ⟨0,le_rfl,by simp⟩

theorem add (h : Tends f x) (t : Tends g y) : Tends (fun n => f n + g n) (x+y) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,t⟩ := t
  refine ⟨C+D,add_nonneg hc hd,fun n => ?_⟩
  rw [show f n + g n - (x+y) = (f n-x)+(g n-y) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h n) (t n))

theorem mul (h : Tends f x) (t : Tends g y) : Tends (fun n => f n * g n) (x*y) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,t⟩ := t
  refine ⟨C * (D + |y|) + |x| * D,by positivity,fun n => ?_⟩
  have bg : |g n| ≤ D + |y| := by
    have q : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    calc
      _ = |g n - y + y| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((t n).trans (by simpa using mul_le_mul_of_nonneg_left q hd)) (le_refl _))
  rw [show f n * g n - x*y = (f n-x)*g n + x*(g n-y) by ring,add_mul,
    mul_right_comm C, mul_assoc |x|]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (h n) bg (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (t n) (abs_nonneg _))

theorem nonneg (h : Tends f x) (hf : ∀ n, 0 ≤ f n) : 0 ≤ x := by
  obtain ⟨C,_,h⟩ := h
  by_contra! neg
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (-x))
  have hx : 0 < -x := by linarith
  have lt : C * ((n:ℝ)+1)⁻¹ < -x := by
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hx).mp hn]
  linarith [(le_abs_self _).trans (h n),hf n]

theorem invstep : Tends (fun n => ((n:ℝ)+1)⁻¹) 0 := by
  refine ⟨1,by norm_num,fun n => ?_⟩
  rw [sub_zero,abs_of_pos (by positivity),one_mul]

end Tends

abbrev Sample (n : ℕ) := Fin ((n+1)^2) → Bool
def eps (b : Bool) : ℝ := if b then 1 else -1
def step (n : ℕ) := ((n:ℝ)+1)⁻¹
def value (n : ℕ) (b : Sample n) : ℝ := ∑ i, step n * eps (b i)
def A (n : ℕ) (f : ℝ → ℝ) := (Fintype.card (Sample n) : ℝ)⁻¹ * ∑ b, f (value n b)

#print axioms Tends.nonneg
#print axioms Tends.mul
end LinearCode.Gauss.Approx
