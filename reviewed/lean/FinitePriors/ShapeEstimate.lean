import ShapeTerm
import Content
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I J D Z : Type} [Fintype I] [Fintype J] [Fintype D] [LinearOrder D] [Fintype Z]
variable {n k j b d a : ℕ} {A₀ R L t : ℝ} {B : ℕ}
variable {A : I → J → ℝ} {y : J → ℝ}
    {P : (I → J → ℝ) → I → J → ℝ} {Q : (I → ℝ) → I → ℝ}

def dimension (row : Z → Fin b) (col : Z → ℕ) : ℝ :=
  (tableaux (fun i => (row i).val) col (Fintype.card Z)).card

def atOne (n : ℕ) (row : Z → Fin b) (col : Z → ℕ) :=
  schur row col (fun _ : Fin n => (1:ℝ))

lemma atOne_nn (n : ℕ) (row : Z → Fin b) (col : Z → ℕ) : 0 ≤ atOne n row col :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => le_rfl.trans (by norm_num : (0:ℝ) ≤ 1)

lemma traceOne (large : 2 ≤ A₀) (bp : 1 ≤ B) (n : ℕ) :
    (∑ _ : Fin n, (1:ℝ)) ≤ (B*n:ℕ)*A₀ := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  apply le_trans (show (n:ℝ) ≤ (B*n:ℕ) by
    exact_mod_cast Nat.le_mul_of_pos_left n bp)
  exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma restriction {f g s S : ℝ} (row col : Fin j → ℕ) (small : ∀ i, col i < n/32)
    (fnu fxi snu sxi : ℝ)
    (fn : 0 < fnu) (sm : 0 ≤ s) (gx : 0 ≤ g)
    (subdim : f*fnu ≤ fxi) (submult : sxi ≤ s*snu)
    (hook1 : g*fxi = sxi)
    (hook2 : j.factorial * snu = fnu * content n row col)
    (bound : s ≤ S^k) :
    j.factorial*g*f ≤ S^k * (2*(n:ℝ))^j := by
  have h := restriction_factor row col small f fnu fxi s snu sxi g fn sm gx subdim submult hook1
    (by simpa only [Fintype.card_fin] using hook2)
  simp only [Fintype.card_fin] at h
  have lo : (n:ℝ) + ↑(n/32) ≤ 2*(n:ℝ) := by
    exact_mod_cast (show n+n/32 ≤ 2*n by omega)
  exact (h.1.trans h.2).trans
    (mul_le_mul bound (pow_le_pow_left₀ (by positivity) lo _) (by positivity) (sm.trans bound))

/-- A single correction from either filter. Spectra and projected powers are
    supplied as finite real coordinates. The projection identity for the
    powers and the two representation-theoretic comparisons remain inputs. -/
theorem both_directions (lam : Fin b → ℕ) (mono : Antitone lam)
    (fits : ∀ i, lam i ≤ d)
    (row : Z → Fin b) (col : Z → ℕ) (box : ∀ i, col i < lam (row i))
    (hm : n/32 ≤ b) (hd : n/32 ≤ d) (pos : 0 < area lam)
    (ha : a ≤ area lam) (hk : area lam ≤ k) (eq : j+Fintype.card Z=k)
    {z : ℝ} (choice : z = Walk.cRow (n/32) lam ∨ z = Walk.cWidth d (n/32) lam)
    (nz : z ≠ 0)
    (x : D → ℝ) (large : 2 ≤ A₀) (bp : 1 ≤ B)
    (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ A₀/2) (trace : (∑ i, x i) ≤ (B*n:ℕ)*A₀)
    (hp : orthogonal P) (hq : finalOrthogonal Q)
    (proj : energy y ≤ dimension row col * schur row col x)
    (hl : 1 ≤ L) (R t : ℝ) :
    let S := A₀*2^(256*B)
    let c := z * (area lam).choose a * k.choose (area lam)
    let error := j.factorial * L^j * energy (block c A y P Q)
    n/32 < k ∧
    (k.factorial*massSq A ≤ R^2 * (t^2)^k * (n:ℝ)^k →
      error ≤ (n:ℝ)^j * R^2 * (64 * t^2 * L * 2^65 * S)^k) ∧
    (∀ (g fnu fxi snu sxi : ℝ) (u v : Fin j → ℕ), (∀ i, v i < n/32) →
      0 < fnu → 0 ≤ g →
      dimension row col * fnu ≤ fxi → sxi ≤ atOne n row col * snu →
      g * fxi = sxi → j.factorial * snu = fnu * content n u v →
      massSq A ≤ R^2 * (t^2)^k * g →
      error ≤ (n:ℝ)^j * R^2 * (64 * t^2 * L * 2 * S * S)^k) := by
  intro S c error
  obtain ⟨hc,support,mult,sch⟩ := both (D:=D) lam mono fits row col box hm hd pos ha hk
    (by omega) choice nz
  have ap : 1 ≤ A₀ := by linarith
  have hs : 0 ≤ S := by unfold S; positivity
  have hf : 0 ≤ dimension row col := by unfold dimension; positivity
  have blockNorm : energy y ≤ dimension row col * S^k :=
    proj.trans (mul_le_mul_of_nonneg_left (sch x A₀ B ap nn small trace) hf)
  refine ⟨support,fun h => row_block hp hq eq hl hs hf hc blockNorm h mult,?_⟩
  intro g fnu fxi snu sxi u v low fn gx subdim submult h₁ h₂ h
  obtain ⟨_,_,_,eye⟩ := both (D:=Fin n) lam mono fits row col box hm hd pos ha hk
    (by omega) choice nz
  have bound : atOne n row col ≤ S^k :=
    eye _ _ _ ap (fun _ => by norm_num) (fun _ => by linarith) (traceOne large bp n)
  exact width_block hp hq (by omega) hl hs hf hc blockNorm h
    (restriction u v low fnu fxi snu sxi fn (atOne_nn n row col) gx subdim submult h₁ h₂ bound)

#print axioms both_directions
end PriorCheck.Shape
