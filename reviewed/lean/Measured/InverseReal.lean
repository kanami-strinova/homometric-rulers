import InverseComponents
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
    {M : ℕ} {u : Mx I → J → Fin M → Mx I → ℝ} {b : Mx I → J → Fin M → ℝ}
    {R : Mx I → Mx I} {T : Mx I → J → ℝ}
set_option maxHeartbeats 1400000

omit [Fintype J] in
theorem components_local
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (data : ∀ A : Mx I, A.PosDef → ∀ i, Components C (u A i) (b A i))
    (target : ∀ A : Mx I, A.PosDef → ∀ i, ∀ᶠ B in 𝓝 A, B.PosDef →
      T B i = T A i + ∑ k, u A i k (white (R A) B - 1)) :
    ∃ P : Mx I → J → Fn (Axis I), (∀ A : Mx I, A.PosDef → ∀ i, Poly (P A i)) ∧
      LocalMean C T P ∧
      ∀ A : Mx I, A.PosDef → ∀ i v,
        mean C A (fun x => (P A i x - v)^2) ≤ (T A i-v)^2 + ∑ k, b A i k := by
  have e (A : Mx I) (i : J) : ∃ p : Fn (Axis I), A.PosDef →
      Poly p ∧ (∀ᶠ B in 𝓝 A, B.PosDef → mean C B p = T B i) ∧
      ∀ v : ℝ, mean C A (fun x => (p x - v)^2) ≤ (T A i-v)^2 + ∑ k, b A i k := by
    by_cases h : A.PosDef
    · obtain ⟨q,p,m,v⟩ := (data A h i).local_rule (fac A h).1 (fac A h).2 (T A i)
      refine ⟨q,fun _ => ⟨p,?_,v⟩⟩
      filter_upwards [m,target A h i] with B hq t hb
      exact (hq hb).trans (t hb).symm
    exact ⟨0,fun ha => False.elim (h ha)⟩
  choose P h using e
  exact ⟨P,fun A a i => (h A i a).1, fun A a i => (h A i a).2.1,
    fun A a i => (h A i a).2.2⟩

/-- Orthogonal components in the identity experiment may be different
at each covariance. The output is a fixed polynomial of paired real samples.
There is no requirement that the components span a space or have positive norms. -/
theorem components_real (N : ℕ)
    (fac : ∀ A : Mx I, A.PosDef → IsUnit (R A) ∧ R A * (R A)ᴴ = A)
    (data : ∀ A : Mx I, A.PosDef → ∀ i, Components (Fin (N/2)) (u A i) (b A i))
    (target : ∀ A : Mx I, A.PosDef → ∀ i, ∀ᶠ B in 𝓝 A, B.PosDef →
      T B i = T A i + ∑ k, u A i k (white (R A) B - 1)) :
    ∃ p : J → Fn (Axis I), (∀ i, Poly (p i)) ∧
      let f := fun (x : Fin N → I → ℝ) i => p i (Stat.scatter x)
      Measurable f ∧
      ∀ (S : Matrix I I ℝ) (hs : S.PosDef),
        (∀ i, Integrable (fun x => f x i) (Stat.observations hs N) ∧
          (∫ x, f x i ∂Stat.observations hs N) = T (Stat.embed S) i) ∧
        ∀ v : J → ℝ,
          Integrable (fun x => ∑ i, (f x i - v i)^2) (Stat.observations hs N) ∧
          (∫ x, ∑ i, (f x i - v i)^2 ∂Stat.observations hs N) ≤
            (∑ i, (T (Stat.embed S) i - v i)^2) + ∑ i, ∑ k, b (Stat.embed S) i k := by
  obtain ⟨P,poly,loc,bd⟩ := components_local fac data target
  obtain ⟨m,r⟩ := observed_rule N T P poly loc
  refine ⟨P 1,poly 1 PosDef.one,m,fun S hs => ⟨(r S hs).1,fun v => ?_⟩⟩
  obtain ⟨i,e⟩ := (r S hs).2 v
  refine ⟨i,e.le.trans ?_⟩
  have h := Stat.embedded_pos hs
  have a (j : J) : Poly (fun x => (P (Stat.embed S) j x - v j)^2) :=
    (Wick.sub_poly (poly _ h j) (.const _)).pow 2
  unfold evalRule
  rw [integral_finset_sum _ (fun j _ => wish_poly_int (Fin (N/2)) h (a j)),
    ←sum_add_distrib]
  exact sum_le_sum fun j _ => bd _ h j (v j)

#print axioms components_local
#print axioms components_real
end PriorCheck.Inverse