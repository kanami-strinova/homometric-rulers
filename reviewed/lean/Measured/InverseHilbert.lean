import GramBase
import Mathlib.MeasureTheory.Function.L2Space
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open Wish
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1200000

def vec (μ : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

theorem vec_inner {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪vec μ f, vec μ g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [vec,vec,dif_pos hf,dif_pos hg,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x a b
  rw [a,b]
  exact mul_comm (g x) (f x)

abbrev Space (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] :=
  Lp ℝ 2 (law J (1 : Mx I))

def lvec (J : Type) [Fintype J] (A : Mx I) : Space I J := vec (law J 1) (likelihood A)

theorem square_mem (J : Type) [Fintype J] :
    ∀ᶠ H in 𝓝 (0 : Mx I), H.IsHermitian →
      MemLp (likelihood (1+H)) 2 (law J 1) := by
  filter_upwards [eventually_square_integrable I J] with H e h
  exact (memLp_two_iff_integrable_sq (likelihood_meas _).aestronglyMeasurable).mpr (e h).2

theorem lvec_kernel (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] :
    ∀ᶠ p in 𝓝 ((0 : Mx I), (0 : Mx I)), p.1.IsHermitian → p.2.IsHermitian →
      (⟪lvec J (1+p.1), lvec J (1+p.2)⟫_ℝ : ℂ) =
      (1 - p.1 * p.2).det⁻¹ ^ Fintype.card J := by
  filter_upwards [eventually_shifted_kernel I J,
    (continuous_fst.tendsto ((0:Mx I),0)).eventually (square_mem J),
    (continuous_snd.tendsto ((0:Mx I),0)).eventually (square_mem J)] with p h a b k l
  unfold lvec
  rw [vec_inner (a k) (b l),←(h k l).2]
  simp only [←Complex.ofReal_mul, integral_complex_ofReal]

theorem lvec_ray (J : Type) [Fintype J] {X Y : Mx I} (hx : X.IsHermitian)
    (hy : Y.IsHermitian) :
    ∀ᶠ p in 𝓝 ((0:ℝ), (0:ℝ)),
      (⟪lvec J (1 + p.1 • X), lvec J (1 + p.2 • Y)⟫_ℝ : ℂ) =
      (1 - ((p.1 * p.2 : ℝ) : ℂ) • (X*Y)).det⁻¹ ^ Fintype.card J := by
  have t : Tendsto (fun a : ℝ × ℝ => (a.1 • X, a.2 • Y)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa only [zero_smul] using
      ((continuous_fst.smul continuous_const).prodMk (continuous_snd.smul continuous_const) :
        Continuous (fun a : ℝ × ℝ => (a.1 • X, a.2 • Y))).tendsto (0,0)
  filter_upwards [t.eventually (lvec_kernel I J)] with p h
  have x : (p.1 • X).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,hx.eq]
  have y : (p.2 • Y).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul,star_trivial,hy.eq]
  rw [h x y,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [Complex.coe_smul]

theorem lvec_pair (J : Type) [Fintype J] {H K : Mx I} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ⟪lvec J (1 + p.1 • H), lvec J (1 + p.2 • K)⟫_ℝ =
      (Gram.kernel (Fintype.card J) (H * K) ((p.1:ℂ) * (p.2:ℂ))).re := by
  filter_upwards [lvec_ray J hH hK] with p h
  simpa only [Complex.ofReal_re,Gram.kernel,Complex.ofReal_mul] using congrArg Complex.re h

#print axioms lvec_pair
#print axioms vec_inner
#print axioms lvec_kernel
#print axioms lvec_ray
end PriorCheck.Inverse