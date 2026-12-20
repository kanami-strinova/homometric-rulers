import GaussianData
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A : Type} [Fintype A] [Nonempty A] {n m : ℕ} {b q s R : ℝ}

private lemma scales (hn : 1 ≤ (n:ℝ)) (hm : (m:ℝ) ≤ 16*R^2*n)
    (hs : 0 < s) (hr : 0 < R) (hq : q = s^2)
    (hmb : (m:ℝ)*b^2 ≤ 4*q) :
    8*(m:ℝ)*(b*2/n) ≤ 128*R*s ∧ 8*(m:ℝ)*(4*(4*q)/n) ≤ (128*R*s)^2 := by
  have p : (0:ℝ) < n := by linarith
  have t := mul_le_mul hm hmb (by positivity) (by positivity)
  have u := mul_le_mul_of_nonneg_left hn (show 0 ≤ R^2*q*n by rw [hq];positivity)
  have v := mul_le_mul_of_nonneg_right hm (show 0 ≤ q by rw [hq];positivity)
  have e : 0 < q := by rw [hq]; positivity
  have f : 0 < R^2*q*n := by positivity
  constructor
  · rw [←mul_div_assoc,div_le_iff₀ p]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (128*R*s),mul_pow (128*R),← hq]
    linarith only [t,u,f]
  · rw [←mul_div_assoc,div_le_iff₀ p,mul_pow (128*R),← hq]
    linarith only [v,f]

def rule (n : ℕ) (c : Bool) (v : A → Space I) (q : ℝ) (Y : Space (Fin n × I)) :=
  proj v (4*q) (stat c Y)

lemma both (hn : 0 < n) (hm0 : 0 < m) (hm : (m:ℝ) ≤ 16*R^2*n)
    (hb : 0 ≤ b) (hs : 0 < s) (hr : 0 < R) (hq : q = s^2)
    (hmb : (m:ℝ)*b^2 ≤ 4*q) (hc : Fintype.card A ≤ 2^(2*m))
    (v : A → Space I) (hnorm : ∀ a, norm (v a) ≤ 4*q)
    (hv : ∀ a i, |v a i| ≤ b) (hu : b ≤ 1/2)
    (c : Bool) (x σ : Space I) (hx : Hull v x) (he : ∀ i, (σ i)^2 = 1+x i) :
    Upper (fun g => err (rule n c v q (raw c x σ g)) x) (1+16*(128*R*s)) := by
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have qb : 0 ≤ 4*q := by rw [hq];positivity
  have ux : ∀ i, |x i| ≤ 1/2 := fun i => (coord_le hx hv i).trans hu
  let L := 128*R*s
  have pl : 0 < L := by unfold L; positivity
  obtain ⟨e,f⟩ := scales pn hm hs hr hq hmb
  let w := weights n c v x
  have bound1 : ∀ a i, 4*((2*m:ℕ):ℝ)*|w a i| ≤ L := by
    intro a i
    push_cast
    rw [← mul_assoc, show (4:ℝ)*2=8 by norm_num]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) e
    have u : |gain c x i.2| ≤ 2 := by
      have k := abs_le.mp (ux i.2)
      cases c <;> simp [gain]; apply abs_le.mpr; constructor <;> linarith
    unfold w weights
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    exact div_le_div_of_nonneg_right (mul_le_mul (hv a _) u (abs_nonneg _) hb) (by positivity)
  have bound2 : ∀ a, 4*((2*m:ℕ):ℝ)*(∑ i,w a i^2) ≤ L^2 := by
    intro a
    push_cast
    rw [← mul_assoc, show (4:ℝ)*2=8 by norm_num]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) f
    exact (weight_norm hn c v x ux a).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnorm a) (by norm_num)) (by positivity))
  obtain ⟨z,hz,d⟩ := major_moment c w m pl hc bound1 bound2
  refine ⟨_,Null.scale 4 hz,?_⟩
  intro g
  have r := prox hx hnorm qb (stat c (raw c x σ g)) (major c w m L g)
    (fun a => by rw [stat_score hn c v x σ he];exact major_ge c w hm0 pl g a)
  change err (proj v (4*q) (stat c (raw c x σ g))) x ≤ 1+16*L+4*(major c w m L g-z)
  linarith

#print axioms both
end LinearCode.Gauss
