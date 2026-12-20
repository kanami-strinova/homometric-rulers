import SpectrumAction

/-! Positivity via exact averaging over stabilizers of colourings. -/
namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [DecidableEq S] [Fintype S] [Fintype D]
variable {a : ℕ} (alt : Bool) (s : Finset S) (c : S → Fin a)

def fixers : Finset (Equiv.Perm S) :=
  (subgroupSlots s).filter fun p => c ∘ p = c

noncomputable def average (f : Tensor S D) : Tensor S D :=
  ∑ p ∈ fixers s c, act alt p f

omit [Fintype D] in
theorem fixers_pos : 0 < (fixers s c).card := by
  apply Finset.card_pos.mpr
  exact ⟨1,Finset.mem_filter.mpr ⟨slot_mem.mpr fun _ _ => rfl,rfl⟩⟩

omit [Fintype D] in
theorem fixers_mul {p q : Equiv.Perm S} (hp : p ∈ fixers s c) (hq : q ∈ fixers s c) :
    p * q ∈ fixers s c := by
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_filter.mpr
  refine ⟨slot_mem.mpr ?_,?_⟩
  · intro i hi
    change p (q i) = i
    rw [slot_mem.mp ht _ hi,slot_mem.mp hs _ hi]
  · exact (congrArg (fun k => k ∘ q) hc).trans hd

omit [Fintype D] in
theorem fixers_inv {p : Equiv.Perm S} (hp : p ∈ fixers s c) : p⁻¹ ∈ fixers s c := by
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨slot_mem.mpr ?_,?_⟩
  · intro i hi
    exact p.injective (by rw [Equiv.Perm.apply_inv_self,slot_mem.mp hs _ hi])
  · funext i
    have h := congrFun hc (p⁻¹ i)
    simpa only [Function.comp_apply,Equiv.Perm.apply_inv_self] using h.symm

theorem average_fixed {p : Equiv.Perm S} (hp : p ∈ fixers s c) (f : Tensor S D) :
    act alt p (average alt s c f) = average alt s c f := by
  unfold average
  rw [map_sum]
  refine Finset.sum_nbij' (fun q => p*q) (fun q => p⁻¹*q)
    (fun _ h => fixers_mul _ _ hp h) (fun _ h => fixers_mul _ _ (fixers_inv _ _ hp) h)
    (fun _ _ => inv_mul_cancel_left _ _) (fun _ _ => mul_inv_cancel_left _ _) ?_
  exact fun q _ => (act_mul alt p q f).symm

theorem average_square (f : Tensor S D) :
    ‖average alt s c f‖ ^ 2 =
      ((fixers s c).card : ℝ) * (⟪f,average alt s c f⟫_ℂ).re := by
  have h : ⟪average alt s c f,average alt s c f⟫_ℂ =
      (fixers s c).card • ⟪f,average alt s c f⟫_ℂ := by
    conv_lhs => lhs; unfold average
    rw [sum_inner,← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp => by
      rw [act_inner,average_fixed alt s c (fixers_inv s c hp)]
  simpa [inner_self_eq_norm_sq_to_K,nsmul_eq_mul,← Complex.ofReal_pow] using congrArg Complex.re h

theorem average_pos (f : Tensor S D) : 0 ≤ (⟪f,average alt s c f⟫_ℂ).re := by
  have h : 0 < ((fixers s c).card : ℝ) := by exact_mod_cast fixers_pos s c
  apply nonneg_of_mul_nonneg_right _ h
  rw [← average_square]
  exact sq_nonneg _

theorem raw_average (a : ℕ) (f : Tensor S D) :
    raw alt a s f = ∑ c : S → Fin a, average alt s c f := by
  unfold raw colouring average fixers
  simp only [Finset.sum_smul,Finset.sum_filter,ite_smul,one_smul,zero_smul]
  rw [Finset.sum_comm]

theorem raw_positive (a : ℕ) (f : Tensor S D) : 0 ≤ (⟪f,raw alt a s f⟫_ℂ).re := by
  rw [raw_average,inner_sum,Complex.re_sum]
  exact Finset.sum_nonneg fun c _ => average_pos alt s c f

#print axioms raw_positive
end PriorCheck.Slot
