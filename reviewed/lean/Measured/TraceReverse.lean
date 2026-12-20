import TraceSigned
import InverseResidual
open Finset Classical Matrix MeasureTheory
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace PriorCheck.TraceGram
open Slot Inverse
open Wish (Mx law)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1250000

/-- A full signed-range bound for one whitened degree, starting at the risk
of an arbitrary measurable real statistic and using all N observations. -/
theorem reverse_degree {N m : ℕ} (n : ℕ) (hn : 0 < N) (hm : 0 < m)
    {S : Matrix I I ℝ} (hs : S.PosDef) {R : Mx I} (hr : IsUnit R)
    (eq : R * Rᴴ = Stat.embed S)
    (f : J → (Fin N → I → ℝ) → ℝ) (v : J → ℝ) (meas : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (fun x => (f i x - v i)^2) (Stat.observations hs N))
    (A : Tensor (Fin n) I →ₗ[ℝ] Tensor (Fin n) I)
    (hA : ∀ h, signed m h → signed m (A h))
    {t : ℝ} (ht : ∀ h, signed m h → ‖A h‖ ≤ t^n * ‖h‖) :
    ∃ (z : J → Space I (Fin N)) (L : J → Tensor (Fin n) I →ₗ[ℝ] ℝ)
      (b : J → Tensor (Fin n) I),
      (∀ i, ⇑(z i) =ᵐ[law (Fin N) 1] fun Z => f i (realData R Z) - v i) ∧
      (∀ i, ∀ X : Mx I, X.IsHermitian → L i (purePower (Fin n) X) =
        ⟪z i,score (Fin N) X n⟫_ℝ) ∧
      (∀ i, signed m (b i)) ∧
      (∀ i h, signed m h → (⟪h,b i⟫_ℂ).re = L i (A h)) ∧
      ∀ w : ℝ, 0 ≤ w →
        (n.factorial:ℝ) * (w/N)^n * (∑ i, ‖b i‖^2) ≤
          (t^2*w*(1+(m:ℝ)/N))^n * ∑ i, ∫ x, (f i x - v i)^2 ∂Stat.observations hs N := by
  choose z hz hnorm using fun i => residual_vector hs hr eq (meas i) (v i) (hi i)
  choose L hl le using fun i => response (z i) n
  simp only [Fintype.card_fin] at le
  obtain ⟨b,hb,e,p⟩ := signed_map hm hn L (fun i => ‖z i‖^2)
    (fun i => sq_nonneg _) le A hA (t:=t) (by simpa only [Fintype.card_fin] using ht)
  refine ⟨z,L,b,hz,hl,hb,e,?_⟩
  simpa only [Fintype.card_fin,hnorm] using p

#print axioms reverse_degree
end PriorCheck.TraceGram
