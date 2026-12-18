import Tableaux
import Content
import Prefix
open Finset
noncomputable section
namespace PriorCheck

/-- Joint scalar and shape estimates used by the two translation filters.
    The identification of the prefix coefficient with the determinant
    (via skew tableaux and Cauchy--Binet) is an explicit hypothesis. -/
theorem translation_core {Z I : Type} [Fintype Z] [Fintype I]
    (D : Prefix Z) (x : Z) (F : Z → ℝ) (limit : ∀ y, |F y| ≤ 1)
    {b n k a l : ℕ} (lam : Fin b → ℕ) (mono : Antitone lam)
    (rank : D.rank x = area lam) (pos : 0 < area lam)
    (hm : n/32 ≤ b) (ha : a ≤ area lam) (hk : area lam ≤ k)
    (rows : I → Fin b) (cols : I → ℕ) (cells : ∀ t, cols t < lam (rows t))
    (w : (Fin b → Fin b) → ℝ) (f : ℝ) (hf : 0 < f)
    (identification : minorSum lam (n/32) w * (area lam).factorial = D.c F x * f)
    (nz : D.c F x ≠ 0) :
    (∑ h ∈ range (area lam + 1), ((area lam).choose h:ℝ) * D.avg x h (D.c F)) = F x ∧
    |D.c F x * (area lam).choose a * k.choose (area lam)| ≤ 8^k ∧
    side lam * (n/32 + side lam) ≤ area lam ∧
    n * side lam ≤ 32 * k ∧ n/32 < area lam ∧
    (tableaux (fun i => (rows i).val) cols l).card ≤ (2 * side lam)^l := by
  have nm : minorSum lam (n/32) w ≠ 0 := by
    intro bad
    rw [bad,zero_mul] at identification
    exact mul_ne_zero nz hf.ne' identification.symm
  have hb := rate_bound lam mono hm w nm pos hk
  refine ⟨?_,?_,durfee_minor lam mono hm w nm,hb.1,hb.2,standard_bound lam mono rows cols cells l⟩
  · rw [← rank];exact D.scalar_filter x F
  · simpa only [rank] using D.translation_factor x F limit (show a ≤ D.rank x by omega)
      (show D.rank x ≤ k by omega)

end PriorCheck
