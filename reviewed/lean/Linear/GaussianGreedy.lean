import GaussianHull
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A : Type} [Fintype A] [Nonempty A]
variable {v : A → Space I} {x y : Space I} {b : ℝ}

/-- A fixed tie break determined solely by the finite set of minimizers. -/
def opt (v : A → Space I) (z : Space I) :=
  univ.filter fun a => ∀ j, dot z (v a) ≤ dot z (v j)

lemma hasopt (v : A → Space I) (z : Space I) : (opt v z).Nonempty := by
  obtain ⟨a,ha,h⟩ := exists_min_image univ (fun a => dot z (v a)) univ_nonempty
  exact ⟨a,mem_filter.mpr ⟨ha,fun j => h j (mem_univ _)⟩⟩

def pick (v : A → Space I) (z : Space I) := v (hasopt v z).choose

lemma pick_le (hx : Hull v x) (z : Space I) : dot z (pick v z) ≤ dot z x := by
  have h := linear hx (fun i => -z i) (B:= -dot z (pick v z)) (fun a => by
    rw [flip_dot]
    exact neg_le_neg ((mem_filter.mp ((hasopt v z).choose_spec)).2 a))
  rwa [flip_dot,neg_le_neg_iff] at h

def step (m : ℕ) : ℝ := 2/((m:ℝ)+2)
lemma step_le (m : ℕ) : 0 ≤ step m ∧ step m ≤ 1 := by
  unfold step
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) m]

def greedy (v : A → Space I) (y : Space I) : ℕ → Space I
  | 0 => v (Classical.arbitrary A)
  | m+1 =>
    let z := greedy v y m
    mix z (pick v (fun i => z i-y i)) (step m)

lemma inside (v : A → Space I) (y : Space I) (m : ℕ) : Hull v (greedy v y m) := by
  induction m with
  | zero => exact vertex _ _
  | succ m ih => exact convex ih (vertex _ _) (step_le _).1 (step_le _).2

lemma gap_expansion (x y z a : Space I) (t : ℝ) :
    err (mix z a t) y - err x y =
      (1-t)*(err z y - err x y) + t^2*(err z a) +
      2*t*(dot (fun i => z i-y i) a - dot (fun i => z i-y i) x) - t*err z x := by
  simp only [mix,err,dot,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma gap (hx : Hull v x) (h : ∀ a, norm (v a) ≤ b) (y : Space I) (m : ℕ) :
    err (greedy v y (m+1)) y - err x y ≤
      (1-step m)*(err (greedy v y m) y - err x y) + (step m)^2*(4*b) := by
  let z := greedy v y m
  let a := pick v (fun i => z i-y i)
  have d : err z a ≤ 4*b := by
    have e : err z a ≤ 2*norm z + 2*norm a := by
      simp only [err,norm,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun i _ => by linarith [sq_nonneg (z i+a i)]
    have f : norm a ≤ b := h _
    have g : norm z ≤ b := cost_le (inside _ _ _) h
    linarith
  change err (mix z a (step m)) y - err x y ≤ _
  rw [gap_expansion]
  have e : dot (fun i => z i-y i) a ≤ dot (fun i => z i-y i) x := pick_le hx _
  have u : 0 ≤ err z x := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg (step m)),
    mul_le_mul_of_nonneg_left e (step_le m).1,mul_nonneg (step_le m).1 u]

#print axioms gap
end LinearCode.Gauss
