import LRRows
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape
variable {b n k j B a d : ℕ} {A₀ L R t : ℝ}

def gram (n : ℕ) (xi : Fin b → ℕ) : ℝ :=
  content n (fun z => (row xi z).val) (col xi) / (area xi).factorial

theorem weighted_restriction (lam mu xi : Fin b → ℕ)
    (mono : Antitone lam) (sub : ∀ i, mu i ≤ lam i)
    (contentBound : content n (fun z => (row xi z).val) (col xi) ≤
      (2*(n:ℝ))^j * boxesProd mu (2*n))
    (eq : j + area mu = k) (xeq : area xi = k)
    (stop : n * side lam ≤ 32*k) (sq : side lam * side lam ≤ k)
    (large : 2 ≤ A₀) (bp : 1 ≤ B) :
    j.factorial * gram n xi * dimension (row mu) (col mu) ≤
      (A₀ * 2^(256*B))^k * (2*(n:ℝ))^j := by
  have weigh := weighted_diagram mu (r:=side lam) (fun i => covers lam mono _ _
    (i.2.isLt.trans_le (sub i.1))) stop sq (show area mu ≤ k by omega)
  have eps : ((2:ℝ)^131)^k ≤ (A₀ * 2^(256*B))^k := by
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (le_mul_of_one_le_left
      (by positivity) (show 1 ≤ A₀ by linarith))) k
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hf : 0 ≤ dimension (row mu) (col mu) := by unfold dimension; positivity
  have pk : 0 < ((area xi).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [gram,←mul_div_assoc,div_mul_eq_mul_div]
  apply (div_le_iff₀ pk).mpr
  rw [xeq]
  calc
    _ ≤ j.factorial * ((2*(n:ℝ))^j * boxesProd mu (2*n)) * dimension (row mu) (col mu) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left contentBound (by positivity)) hf
    _ = (2*(n:ℝ))^j * j.factorial *
        (dimension (row mu) (col mu) * boxesProd mu (2*n)) := by ring
    _ ≤ (2*(n:ℝ))^j * j.factorial *
        ((area mu).factorial * ((2:ℝ)^131)^k) :=
      mul_le_mul_of_nonneg_left weigh (by positivity)
    _ = (2*(n:ℝ))^j * (j.factorial * ((area mu).factorial:ℝ)) * ((2:ℝ)^131)^k := by ring
    _ ≤ (2*(n:ℝ))^j * k.factorial * (A₀ * 2^(256*B))^k :=
      mul_le_mul (mul_le_mul_of_nonneg_left (factorial_pair eq) (by positivity))
        eps (by positivity) (by positivity)
    _ = _ := by ring

/-- A direct replacement for the restriction bound. Only the skew reading
word is used. Neither a branching multiplicity nor a hook identity is needed. -/
theorem direct_restriction (lam mu xi : Fin b → ℕ)
    (mono : Antitone lam) (sub : ∀ i, mu i ≤ lam i)
    (subxi : ∀ i, mu i ≤ xi i)
    (word : Word (fun i => xi i - mu i) (n/32))
    (eq : j + area mu = k) (xeq : area xi = k)
    (stop : n * side lam ≤ 32*k) (sq : side lam * side lam ≤ k)
    (large : 2 ≤ A₀) (bp : 1 ≤ B) :
    j.factorial * gram n xi * dimension (row mu) (col mu) ≤
      (A₀ * 2^(256*B))^k * (2*(n:ℝ))^j := by
  have skew (i : Fin b) : mu i ≤ xi i ∧ xi i ≤ mu i + n := by
    have h : xi i - mu i ≤ n/32 := row_size word i
    exact ⟨subxi i, by have := subxi i; omega⟩
  have contentBound : content n (fun z => (row xi z).val) (col xi) ≤
      (2*(n:ℝ))^j * boxesProd mu (2*n) := by
    refine (upper_content xi n).trans ?_
    exact_mod_cast main_product skew (eq.trans xeq.symm)
  exact weighted_restriction lam mu xi mono sub contentBound eq xeq stop sq large bp

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [LinearOrder D]
    {A : I → J → ℝ} {y : J → ℝ}
    {P : (I → J → ℝ) → I → J → ℝ} {Q : (I → ℝ) → I → ℝ}

theorem general_estimate (lam mu xi : Fin b → ℕ)
    (mono : Antitone lam) (sub : ∀ i, mu i ≤ lam i) (fits : ∀ i, lam i ≤ d)
    (contentBound : content n (fun z => (row xi z).val) (col xi) ≤
      (2*(n:ℝ))^j * boxesProd mu (2*n))
    (eq : j + area mu = k) (xeq : area xi = k)
    (hm : n/32 ≤ b) (hd : n/32 ≤ d) (pos : 0 < area lam)
    (ha : a ≤ area lam) (hk : area lam ≤ k)
    {z : ℝ} (choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam)
    (nz : z ≠ 0) (x : D → ℝ) (large : 2 ≤ A₀) (bp : 1 ≤ B)
    (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ A₀/2) (trace : (∑ i, x i) ≤ (B*n:ℕ)*A₀)
    (hp : orthogonal P) (hq : finalOrthogonal Q)
    (proj : energy y ≤ dimension (row mu) (col mu) * schur (row mu) (col mu) x)
    (hl : 1 ≤ L) (coeff : massSq A ≤ R^2 * (t^2)^k * gram n xi) :
    let S := A₀*2^(256*B)
    let c := z * (area lam).choose a * k.choose (area lam)
    n/32 < k ∧ j.factorial * L^j * energy (block c A y P Q) ≤
      (n:ℝ)^j * R^2 * (64 * t^2 * L * 2 * S * S)^k := by
  intro S c
  have box (z : Cell mu) : col mu z < lam (row mu z) := z.2.isLt.trans_le (sub z.1)
  obtain ⟨hc,hq₀,stop,low,_⟩ := Walk.both_cutoffs (l:=area mu)
    lam mono fits _ _ box hm hd pos ha hk choice nz
  have sq : side lam * side lam ≤ k := le_trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) (hq₀.trans hk)
  have bd := growth lam mono _ _ box stop (show Fintype.card (Cell mu) ≤ k by
    rw [cell_card];omega) x nn (by linarith : 1 ≤ A₀) small B trace
  have hf : 0 ≤ dimension (row mu) (col mu) := by unfold dimension;positivity
  have bound := proj.trans (mul_le_mul_of_nonneg_left bd hf)
  have hS : 0 ≤ S := by unfold S;positivity
  exact ⟨low.trans_le hk, width_block hp hq (by omega) hl hS hf hc bound coeff
    (weighted_restriction lam mu xi mono sub contentBound eq xeq stop sq large bp)⟩

theorem width_estimate (lam mu xi : Fin b → ℕ)
    (mono : Antitone lam) (sub : ∀ i, mu i ≤ lam i) (fits : ∀ i, lam i ≤ d)
    (subxi : ∀ i, mu i ≤ xi i)
    (word : Word (fun i => xi i - mu i) (n/32))
    (eq : j + area mu = k) (xeq : area xi = k)
    (hm : n/32 ≤ b) (hd : n/32 ≤ d) (pos : 0 < area lam)
    (ha : a ≤ area lam) (hk : area lam ≤ k)
    {z : ℝ} (choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam)
    (nz : z ≠ 0) (x : D → ℝ) (large : 2 ≤ A₀) (bp : 1 ≤ B)
    (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ A₀/2) (trace : (∑ i, x i) ≤ (B*n:ℕ)*A₀)
    (hp : orthogonal P) (hq : finalOrthogonal Q)
    (proj : energy y ≤ dimension (row mu) (col mu) * schur (row mu) (col mu) x)
    (hl : 1 ≤ L) (coeff : massSq A ≤ R^2 * (t^2)^k * gram n xi) :
    let S := A₀*2^(256*B)
    let c := z * (area lam).choose a * k.choose (area lam)
    n/32 < k ∧ j.factorial * L^j * energy (block c A y P Q) ≤
      (n:ℝ)^j * R^2 * (64 * t^2 * L * 2 * S * S)^k := by
  have skew (i : Fin b) : mu i ≤ xi i ∧ xi i ≤ mu i + n := by
    have h : xi i - mu i ≤ n/32 := row_size word i
    exact ⟨subxi i, by have := subxi i; omega⟩
  have contentBound : content n (fun z => (row xi z).val) (col xi) ≤
      (2*(n:ℝ))^j * boxesProd mu (2*n) := by
    refine (upper_content xi n).trans ?_
    exact_mod_cast main_product skew (eq.trans xeq.symm)
  exact general_estimate lam mu xi mono sub fits contentBound eq xeq hm hd pos ha hk choice nz
    x large bp nn small trace hp hq proj hl coeff

#print axioms weighted_restriction
#print axioms direct_restriction
#print axioms width_estimate
end PriorCheck.Branch