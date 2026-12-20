import SmallSample
open Finset Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace LinearCode.Gauss.Normal
variable {I : Type} [Fintype I] {n j r : ℕ}

/-- Exact output law, including independence across samples and coordinates. -/
theorem observed_law (n : ℕ) (x σ : I → ℝ) (hs : ∀ i, 0 < σ i ∧ (σ i)^2 = 1+x i)
    (c : Bool) :
    (law (Fin n × I)).map (raw c x σ) =
      Measure.pi (fun p : Fin n × I => if c then gaussianReal 0 ⟨1 + x p.2,
        (hs p.2).2 ▸ sq_nonneg (σ p.2)⟩ else gaussianReal (x p.2) 1) := by
  cases c with
  | false =>
    have e : (raw (n:=n) false x σ) =
        fun g => g + (fun p : Fin n × I => x p.2) := by
      funext g i; exact add_comm _ _
    rw [e]
    exact Shift.translated _
  | true =>
    let u := fun p : Fin n × I => fun z : ℝ => σ p.2 * z
    have m : Measurable (raw (n:=n) true x σ) :=
      measurable_pi_lambda _ (fun p => measurable_const.mul (measurable_pi_apply p))
    simp only [ite_true]
    symm
    apply Measure.pi_eq
    intro s h
    rw [Measure.map_apply m (MeasurableSet.univ_pi h)]
    have e : raw (n:=n) true x σ ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun p => u p ⁻¹' s p) := by ext; simp [raw,u]
    rw [e,law,Measure.pi_pi]
    apply prod_congr rfl
    intro p _
    have e' := gaussianReal_map_const_mul (μ:=0) (v:=1) (σ p.2)
    rw [← Measure.map_apply (measurable_const.mul measurable_id : Measurable (u p)) (h p)]
    change (gaussianReal 0 1).map (σ p.2 * ·) _ = _
    rw [e',mul_zero,mul_one]
    congr 2
    exact Subtype.ext (hs p.2).2

theorem actual_floor (hn : 0 < n) (hf : FloorChoice j n r) :
    ⌊(j:ℝ) / (4 * Real.sqrt n)⌋₊ = r := by
  have h : 0 < (4:ℝ)*Real.sqrt n := by positivity
  have lo : 16*(r:ℝ)^2*n ≤ (j:ℝ)*j := by exact_mod_cast hf.1
  have hi : (j:ℝ)*j < 16*((r:ℝ)+1)^2*n := by exact_mod_cast hf.2
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (j:ℝ)/(4*Real.sqrt n))).mpr
  rw [le_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [lo]
  · by_contra! he
    have u := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at u
    nlinarith only [hi,u]

#print axioms observed_law
#print axioms actual_floor
end LinearCode.Gauss.Normal