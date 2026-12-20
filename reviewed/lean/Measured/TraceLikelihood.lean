import TraceSmooth
open Finset Matrix Filter
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.TraceGram
open LinearCode.Gauss Wish Gram
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
set_option maxHeartbeats 1000000

def ray (X : Mx I) (t : ℝ) := 1 + t • X

omit [Fintype I] in
lemma ray_eq (X : Mx I) (t : ℝ) : ray X t = 1 - (t:ℂ) • (-X) := by
  simp [ray,Complex.coe_smul]

omit [Fintype I] in
lemma ray_herm {X : Mx I} (hx : X.IsHermitian) (t : ℝ) : (ray X t).IsHermitian := by
  unfold ray IsHermitian
  rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,hx.eq]

lemma entry_an (X : Mx I) (i j : I) :
    AnalyticAt ℝ (fun t => (ray X t)⁻¹ i j) 0 := by
  have r : AnalyticAt ℝ (fun z : ℂ => (1 - z • (-X))⁻¹ i j) (Complex.ofRealCLM 0) := by
    rw [map_zero]
    exact (anInvEntry (-X) i j).restrictScalars
  simp_rw [ray_eq]
  exact r.comp (Complex.ofRealCLM.analyticAt 0)

lemma det_an (X : Mx I) :
    AnalyticAt ℝ (fun t => (ray X t).det.re⁻¹) 0 := by
  have r : AnalyticAt ℝ (fun z : ℂ => (1 - z • (-X)).det) (Complex.ofRealCLM 0) := by
    rw [map_zero]
    exact (anDet _ (anEntry (-X))).restrictScalars
  have b : AnalyticAt ℝ (fun t => (ray X t).det) 0 := by
    simp_rw [ray_eq]
    exact r.comp (Complex.ofRealCLM.analyticAt 0)
  exact ((Complex.reCLM.analyticAt _).comp b).inv (by simp [ray])

lemma encode_an (X : Mx I) (i : Scatter.Axis I) :
    AnalyticAt ℝ (fun t => Scatter.encode (ray X t)⁻¹ i) 0 := by
  have v : AnalyticAt ℝ (fun t => (1 - (ray X t)⁻¹) i.1 i.2.1) 0 :=
    analyticAt_const.sub (entry_an X i.1 i.2.1)
  simp only [Scatter.encode]
  split
  · exact ((Complex.imCLM.analyticAt _).comp v).neg
  · exact (Complex.reCLM.analyticAt _).comp v

def scoreFn (a : ℕ) (X : Mx I) (t : ℝ) : Fn (Scatter.Axis I) :=
  fun x => (ray X t).det.re⁻¹ ^ a *
    Real.exp (Scatter.dot (Scatter.encode (ray X t)⁻¹) x)

lemma score_family (a : ℕ) (X : Mx I) : Family (scoreFn a X) := by
  refine Family.mul (Family.scalar ((det_an X).pow a)) (Family.exp ?_ ?_)
  · exact Family.sum univ (fun i t x => Scatter.encode (ray X t)⁻¹ i * x i)
      (fun i => (Family.scalar (encode_an X i)).mul (.variableAt i))
  · intro x
    simp [ray,Scatter.dot,Scatter.encode]

theorem score_law {X : Mx I} (hx : X.IsHermitian) (t : ℝ) (Z : J → I → ℂ) :
    likelihood (ray X t) Z = scoreFn (Fintype.card J) X t (Scatter.scatter Z) := by
  rw [likelihood_exp,scoreFn]
  congr 2
  let θ := Scatter.encode (ray X t)⁻¹
  have e (j : J) : quad (1 - (ray X t)⁻¹) (Z j) = Scatter.dot θ (Scatter.cell (Z j)) := by
    have r := Scatter.quad_eq θ (Z j)
    rw [show Scatter.precision θ = (ray X t)⁻¹ from Scatter.decoded (ray_herm hx t).inv] at r
    rw [quad,sub_mulVec,one_mulVec,dotProduct_sub,Complex.sub_re,Scatter.mass_eq,r]
    ring
  simp only [e,Scatter.dot,Scatter.scatter,mul_sum,θ]
  exact sum_comm

#print axioms score_family
#print axioms score_law
end PriorCheck.TraceGram