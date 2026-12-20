import InverseLocal
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {C I K J : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype C]
  {A : Mx I} {p : K → Fn (Axis I)} {g : K → ℝ}
set_option maxHeartbeats 1000000

/-- A positive-degree likelihood block at A. The spectral inner products
    concern basis elements only, independently of any target. -/
structure Frame (C : Type) [Fintype C] (A : Mx I) (p : K → Fn (Axis I))
    (g : K → ℝ) (u : Mx I → K → ℝ) : Prop extends Spectrum C A p g where
  van : ∀ k, u A k = 0
  mixed : ∃ R : Mx I, IsUnit R ∧ R * Rᴴ = A ∧
    ∀ᶠ B in 𝓝 A, B.PosDef → ∀ k,
      (∫ Z, likelihoodAt R B Z * p k (scatter Z) ∂law C A) = g k * u B k

def expansion (T : Mx I → J → ℝ) (A : Mx I) (c : K → J → ℝ)
    (u : Mx I → K → ℝ) :=
  ∀ᶠ B in 𝓝 A, B.PosDef → ∀ i, T B i = T A i + ∑ k, c k i * u B k

variable {u : Mx I → K → ℝ}

omit [Fintype K] in
lemma frame_response (s : Frame C A p g u) :
    ∀ᶠ B in 𝓝 A, B.PosDef → ∀ k, mean C B (p k) = g k * u B k := by
  obtain ⟨R,hr,eq,h⟩ := s.mixed
  filter_upwards [h] with B hb hB k
  exact (response C hr eq hB (p k)).trans (hb hB k)

omit [Fintype K] in
lemma frame_center (s : Frame C A p g u) (k : K) :
    mean C A (p k) = 0 := by
  rw [(frame_response s).self_of_nhds s.pos k,s.van,mul_zero]

def statistic (T : Mx I → J → ℝ) (P : Mx I → K → Fn (Axis I))
    (G : Mx I → K → ℝ) (c : Mx I → K → J → ℝ) (A : Mx I) :=
  estimate (P A) (G A) (c A) (T A)

variable {T : Mx I → J → ℝ} {P : Mx I → K → Fn (Axis I)}
    {G : Mx I → K → ℝ} {c : Mx I → K → J → ℝ}
    {U : Mx I → Mx I → K → ℝ}

theorem local_unbiased
    (data : ∀ A : Mx I, A.PosDef → Frame C A (P A) (G A) (U A))
    (target : ∀ A : Mx I, A.PosDef → expansion T A (c A) (U A)) :
    LocalMean C T (statistic T P G c) := by
  intro A a i
  filter_upwards [frame_response (data A a),target A a] with B r e h
  exact (estimate_mean (data A a).toSpectrum h (r h) (c A) (T A) i).trans (e h i).symm

theorem observed_exact [Fintype J] (N : ℕ)
    (data : ∀ A : Mx I, A.PosDef → Frame (Fin (N/2)) A (P A) (G A) (U A))
    (target : ∀ A : Mx I, A.PosDef → expansion T A (c A) (U A)) :
    let f := realRule N (statistic T P G c)
    Measurable f ∧
    ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
      (∀ i, Integrable (fun x => f x i) (Stat.observations hs N) ∧
        (∫ x, f x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
      ∀ v : J → ℝ,
        Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
        (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) =
        (∑ i, (T (Stat.embed S) i - v i)^2) +
          ∑ k, ∑ i, (c (Stat.embed S) k i)^2 / G (Stat.embed S) k := by
  obtain ⟨m,q⟩ := observed_rule N T (statistic T P G c)
    (fun A h => estimate_poly (data A h).poly _ _ _) (local_unbiased data target)
  refine ⟨m,fun S hs => ⟨(q S hs).1,fun v => ?_⟩⟩
  have a := data _ (Stat.embedded_pos hs)
  obtain ⟨i,e⟩ := (q S hs).2 v
  exact ⟨i,e.trans (risk a.toSpectrum (frame_center a) _ _ _)⟩

#print axioms local_unbiased
#print axioms observed_exact
end PriorCheck.Inverse