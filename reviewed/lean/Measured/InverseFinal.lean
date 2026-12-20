import InverseFrame
import InverseBound
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C K L J : Type} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype K] [Fintype J]
    {R : Mx I → Mx I} {X : L → Mx I} {d : K → ℕ} {w : K → L → ℝ} {g : K → ℝ}
    {T : Mx I → J → ℝ} {c : Mx I → K → J → ℝ}
set_option maxHeartbeats 1600000

omit [Fintype K] in
lemma frames (C : Type) [Fintype C]
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (hx : ∀ l, (X l).IsHermitian) (hd : ∀ k, 0 < d k) (pos : ∀ k, 0 < g k)
    (diag : ∀ k j, kernelMatrix (Fintype.card C) X d w k j = if k = j then g k else 0) :
    ∃ P : Mx I → K → Fn (Axis I), ∀ A : Mx I, A.PosDef →
      Frame C A (P A) g (normalized (Fintype.card C) X d w g (R A)) := by
  suffices ∀ A : Mx I, ∃ p, A.PosDef →
        Frame C A p g (normalized (Fintype.card C) X d w g (R A)) by
    choose P h using this
    exact ⟨P,h⟩
  intro A
  by_cases ha : A.PosDef
  · obtain ⟨p,hp⟩ := construct C (fac A ha).1 (fac A ha).2 hx hd pos diag
    exact ⟨p,fun _ => hp⟩
  · exact ⟨0,fun h => False.elim (ha h)⟩

/-- One statistic built at identity for all real covariances and targets.
    Input identities concern only finite Hermitian matrices, the deterministic
    expansion of T and derivatives of an explicit scalar determinant kernel. -/
theorem real_estimator (N : ℕ)
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (hx : ∀ l, (X l).IsHermitian) (hd : ∀ k, 0 < d k) (pos : ∀ k, 0 < g k)
    (diag : ∀ k j, kernelMatrix (N/2) X d w k j = if k = j then g k else 0)
    (target : ∀ A : Mx I, A.PosDef →
      expansion T A (c A) (normalized (N/2) X d w g (R A))) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let f := fun (x : Fin N → I → ℝ) i => p i (Stat.scatter x)
      Measurable f ∧
      ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
        (∀ i, Integrable (fun x => f x i) (Stat.observations hs N) ∧
          (∫ x, f x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
        ∀ v : J → ℝ,
          Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
          (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) =
          (∑ i, (T (Stat.embed S) i - v i)^2) +
            ∑ k, ∑ i, (c (Stat.embed S) k i)^2 / g k := by
  obtain ⟨P,h⟩ := frames (Fin (N/2)) fac hx hd pos (w:=w) (by simpa using diag)
  simp only [Fintype.card_fin] at h
  refine ⟨statistic T P (fun _ => g) c 1,
    estimate_poly (h 1 PosDef.one).poly g (c 1) (T 1), ?_⟩
  exact observed_exact (G:=fun _ => g) (U:=fun A => normalized (N/2) X d w g (R A))
    N h target

omit [Fintype K] in
lemma shaped_pos {N n : ℕ} (block : n ≤ 4*N) (s : shaped N n d g) :
    ∀ k, 0 < g k := by
  intro k
  obtain ⟨r,l,e,z⟩ := s k
  rw [z]
  exact div_pos (lt_of_lt_of_le
    (pow_pos (by exact_mod_cast (show 0 < N/2+1-n/32 by omega)) _) (row_lower r l e))
    (by positivity)

theorem real_bound {N n M : ℕ} (hn : 0 < n) (block : n ≤ 4*N)
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (hx : ∀ l, (X l).IsHermitian) (order : ∀ k, d k ∈ Icc 1 M)
    (s : shaped N n d g)
    (diag : ∀ k j, kernelMatrix (N/2) X d w k j = if k = j then g k else 0)
    (target : ∀ A : Mx I, A.PosDef →
      expansion T A (c A) (normalized (N/2) X d w g (R A))) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let f := fun (x : Fin N → I → ℝ) i => p i (Stat.scatter x)
      Measurable f ∧
      ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
        (∀ i, Integrable (fun x => f x i) (Stat.observations hs N) ∧
          (∫ x, f x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
        ∀ (v : J → ℝ) (D : ℕ → ℝ),
          (∀ j ∈ Icc 1 M, (∑ k, if d k = j then ∑ i, (c (Stat.embed S) k i)^2 else 0) ≤
            (9:ℝ)^j * D j) →
          Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
          (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) ≤
            (∑ i, (T (Stat.embed S) i - v i)^2) +
              ∑ j ∈ Icc 1 M, (j.factorial * (96/(n:ℝ))^j) * D j := by
  obtain ⟨p,hp,m,r⟩ := real_estimator N fac hx (fun k => (mem_Icc.mp (order k)).1)
    (shaped_pos block s) diag target
  refine ⟨p,hp,m,fun S hs => ⟨(r S hs).1,fun v D e => ?_⟩⟩
  obtain ⟨i,q⟩ := (r S hs).2 v
  exact ⟨i,q.le.trans (add_le_add le_rfl (by_degree hn block s _ order D e))⟩

#print axioms frames
#print axioms real_estimator
#print axioms real_bound
end PriorCheck.Inverse