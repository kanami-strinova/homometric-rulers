import GaussianZero
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}

lemma positive_root {q : ℝ} (hp : 0 < q) : ∃ s : ℝ, 0 < s ∧ s^2 = q := by
  by_cases h : q ≤ 1
  · obtain ⟨x,hx,_,he⟩ := ScaleRoots.root_unit hp h (n:=2) (by decide)
    exact ⟨x,hx,he⟩
  obtain ⟨x,hx,_,he⟩ := ScaleRoots.root_unit (a:=1/q) (n:=2)
    (by positivity) ((div_le_iff₀ hp).mpr (by linarith)) (by decide)
  refine ⟨1/x,by positivity,?_⟩
  rw [div_pow,he,one_pow,one_div_one_div]

def rate (r : ℕ) (s : ℝ) := 1 + 16*(128*((r:ℝ)+1)*s)

def Comparison (k r n : ℕ) (t s : ℝ) : Prop :=
  Hull (vertices (k:=k) (r:=r) t) (fun _ => 0) ∧
  ∀ x : Space (Coord k r), Hull (vertices t) x →
    (∀ i, |x i| ≤ 1/2) ∧ norm x ≤ 4*2^r ∧
    ∃ σ : Space (Coord k r), (∀ i, 0 < σ i ∧ (σ i)^2 = 1+x i) ∧
      ∀ c : Bool, Upper (fun g => err (rule n c (vertices t) (2^r) (raw c x σ g)) x) (rate r s)

theorem models (hk : 4 ≤ k) (hr : 2 ≤ r) (hn : 0 < n)
    (hm : (k+r)*(k+r) ≤ 16*(r+1)^2*n)
    {t s : ℝ} (ht : 0 < t) (he : t^2*2^r = dim k r - 2)
    (hs : 0 < s) (hq : s^2 = 2^r) : Comparison k r n t s := by
  let m := (k+r)*(k+r)
  let b := t*delta (dim k r) (2^r)
  have hd : 16*(2:ℝ)^r ≤ dim k r := by
    rw [dim,pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (show (16:ℝ) ≤ 2^4 by norm_num)
        (pow_le_pow_right₀ (by norm_num) hk)) (by positivity)
  have qp : (4:ℝ) ≤ 2^r :=
    le_trans (show (4:ℝ) ≤ 2^2 by norm_num) (pow_le_pow_right₀ (by norm_num) hr)
  have dp : 1 < dim k r := by linarith
  obtain ⟨hb,hb2,hb3⟩ := amp qp hd ht he
  let v := vertices (k:=k) (r:=r) t
  have hv : ∀ a i, |v a i| ≤ b := by
    have e : 0 < 1/dim k r := one_div_pos.mpr (by linarith)
    have d : 1/dim k r ≤ 1 := (div_le_iff₀ (by linarith : 0 < dim k r)).mpr (by linarith)
    intro a i
    unfold v vertices target entry
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb (by
      apply abs_le.mpr; split <;> constructor <;> linarith)
  have hnorm : ∀ a, norm (v a) ≤ 4*2^r := fun a => (vertex_norm t a).trans hb2
  have d : (m:ℝ) ≤ dim k r := by
    unfold m dim
    exact_mod_cast (sq_dim (j:=k+r) (by omega))
  have hmb := (mul_le_mul_of_nonneg_right d (sq_nonneg b)).trans hb2
  have hc : Fintype.card (Mat k r) ≤ 2^(2*m) := by
    rw [size_mat]
    exact Nat.pow_le_pow_right (by decide) (show m ≤ 2*m by omega)
  have pm : 0 < m := Nat.mul_pos (by omega) (by omega)
  refine ⟨contains_zero _ _ _,?_⟩
  intro x hx
  have u := fun i => (coord_le hx hv i).trans hb3
  choose σ hσ using fun i => positive_root (show 0 < 1+x i by linarith [(abs_le.mp (u i)).1])
  refine ⟨u,cost_le hx hnorm,σ,hσ,fun c => ?_⟩
  exact both hn pm (R:=(r:ℝ)+1) (by exact_mod_cast hm)
    hb hs (by positivity) hq.symm hmb hc v hnorm hv hb3 c x σ hx (fun i => (hσ i).2)

#print axioms models
end LinearCode.Gauss
