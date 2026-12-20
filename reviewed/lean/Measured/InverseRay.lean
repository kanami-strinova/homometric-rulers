import InverseHilbert
import GramSlope
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open Wish
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 900000

abbrev ray (C : Type) [Fintype C] (X : Mx I) := fun t : ℝ => lvec C (1 + t • X)

lemma ray_pair (C : Type) [Fintype C] {X Y : Mx I} (hx : X.IsHermitian)
    (hy : Y.IsHermitian) :
    Gram.paired (ray C X) (ray C Y) (Gram.kernel (Fintype.card C) (X * Y)) :=
  lvec_pair C hx hy

lemma fixed_ray (C : Type) [Fintype C] {X : Mx I} (hx : X.IsHermitian) :
    ∀ᶠ Y in 𝓝 (0 : Mx I), Y.IsHermitian →
      ∀ᶠ t : ℝ in 𝓝 0, ⟪ray C X t, lvec C (1+Y)⟫_ℝ =
        (Gram.kernel (Fintype.card C) (X*Y) t).re := by
  have a := lvec_kernel I C
  rw [nhds_prod_eq] at a
  obtain ⟨u,hu,v,hv,p⟩ := eventually_prod_iff.mp a
  have h : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using
      ((continuous_id.smul continuous_const) : Continuous (fun t : ℝ => t • X)).tendsto 0
  filter_upwards [hv] with Y e hy
  filter_upwards [h.eventually hu] with t d
  have x : (t • X).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,hx.eq]
  simpa only [Complex.ofReal_re,Gram.kernel,Complex.coe_smul,Matrix.smul_mul]
    using congrArg Complex.re (p d e x hy)

#print axioms ray_pair
#print axioms fixed_ray
end PriorCheck.Inverse