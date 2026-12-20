import TraceLift
import TraceScalar
import TraceCoefficient
import InverseRay
open Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.TraceGram
open LinearCode.Gauss Wish Gram
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1300000

theorem jet_representative {f : ℝ → Lp ℝ 2 μ} {g : ℝ → Ω → ℝ} {K : ℂ → ℂ}
    (hf : paired f f K) (hk : AnalyticAt ℂ K 0)
    (hg : ∀ x, AnalyticAt ℝ (fun t => g t x) 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ⇑(f t) =ᵐ[μ] g t) (n : ℕ) :
    ⇑(jet f n) =ᵐ[μ] fun x => iteratedDeriv n (fun t => g t x) 0 / n.factorial := by
  induction n generalizing f g K with
  | zero => simpa [jet] using h.self_of_nhds
  | succ n ih =>
    have v := ih (g:=fun t x => dslope (fun u => g u x) 0 t)
      (hf.shift hk hf hk hf hk) (anShift hk) (fun x => real_an (hg x)) (pass_step hf hk hg h)
    rw [jet]
    exact v.mono fun x hx => hx.trans (real_coeff (hg x) n)

lemma real_score (J : Type) [Fintype J] {X : Mx I} (hx : X.IsHermitian) :
    ∀ᶠ t in 𝓝 (0:ℝ), ⇑(Inverse.ray J X t) =ᵐ[law J 1]
      fun Z => scoreFn (Fintype.card J) X t (Scatter.scatter Z) := by
  have cv : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using
      (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • X)).tendsto 0
  filter_upwards [cv.eventually (Inverse.square_mem J)] with t a
  have h : (t • X).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,hx.eq]
  have p := a h
  unfold Inverse.ray Inverse.lvec Inverse.vec
  rw [dif_pos p]
  exact p.coeFn_toLp.mono fun x e => e.trans (score_law hx t x)

/-- A polynomial in scatter entries represents the true L² likelihood
    coefficient, in any finite dimension and any order. -/
theorem jet_poly (J : Type) [Fintype J] {X : Mx I} (hx : X.IsHermitian) (k : ℕ) :
    ∃ p, Poly p ∧ (⇑(jet (Inverse.ray J X) k) =ᵐ[law J 1] fun Z => p (Scatter.scatter Z)) := by
  have s := score_family (Fintype.card J) X
  let p := fun x => iteratedDeriv k (fun t => scoreFn (Fintype.card J) X t x) 0 / k.factorial
  have hp : Poly p := by
    unfold p
    simp only [div_eq_mul_inv]
    exact (s.iterated k).mul (.const _)
  exact ⟨p,hp,jet_representative (g:=fun t Z => scoreFn (Fintype.card J) X t (Scatter.scatter Z))
    (Inverse.ray_pair J hx hx) (anKernel _ _) (fun x => s.analytic _) (real_score J hx) k⟩

theorem jet_operator (J : Type) [Fintype J] {X Y : Mx I}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (k l : ℕ) :
    ⟪jet (Inverse.ray J X) k,jet (Inverse.ray J Y) l⟫_ℝ =
      if k=l then
        (⟪Slot.purePower (Fin l) Y,Slot.applyKernel (Slot.gram (Fintype.card J))
          (Slot.purePower (Fin l) X)⟫_ℂ).re else 0 := by
  rw [hermitian_pair _ X Y hy]
  exact jet_pair (Inverse.ray_pair J hx hx) (anKernel _ _) (Inverse.ray_pair J hy hy)
    (anKernel _ _) (Inverse.ray_pair J hx hy) (anKernel _ _) k l

#print axioms jet_poly
#print axioms jet_operator
end PriorCheck.TraceGram