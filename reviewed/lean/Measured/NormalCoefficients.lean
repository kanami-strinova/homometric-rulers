import NormalWick
import NormalBessel
import WickWords
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {j : ℕ}

omit [Fintype I] in
lemma counts_hist (w : Word I j) : counts (List.ofFn w) = hist w := by
  funext i
  rw [counts,List.ofFn_eq_map,hist,Fintype.card_subtype]
  rw [← Multiset.coe_count,← Multiset.map_coe]
  rw [Multiset.count_map,Finset.card,Finset.filter_val,Fin.univ_def]
  simp [eq_comm]

theorem integral_coefficient (s : ℝ) (w : Word I j) (f : Fn I) :
    coeffW (hist w) f / (j.factorial * s^j) =
      ∫ x, f x * along (List.ofFn w) (ratio s x) 0 / j.factorial ∂law I := by
  simp only [derivative_at_zero,counts_hist,hist_degree]
  have e (x : I → ℝ) :
      f x * (Wp 1 (hist w) x / s^j) / j.factorial =
      Wp 1 (hist w) x * f x / (j.factorial * s^j) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [e,integral_div,coeffW]

#print axioms counts_hist
#print axioms integral_coefficient
end PriorCheck.Wick