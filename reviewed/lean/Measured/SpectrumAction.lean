import SpectrumSplit

namespace PriorCheck.Slot
open scoped InnerProductSpace
variable {S D : Type} [DecidableEq S] [Fintype S] [Fintype D]

noncomputable def act (alt : Bool) (p : Equiv.Perm S) : Module.End ℂ (Tensor S D) where
  toFun f := (WithLp.equiv 2 _).symm fun x => weight alt p * f (rowPerm p x)
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_left_comm (weight alt p) c (f (rowPerm p x))

variable (alt : Bool)
omit [Fintype D] in
theorem weight_mul (p q : Equiv.Perm S) :
    weight alt (p * q) = weight alt p * weight alt q := by
  cases alt <;> simp [weight]

omit [Fintype D] in
theorem weight_inv (p : Equiv.Perm S) : weight alt p⁻¹ = star (weight alt p) := by
  cases alt <;> simp [weight]

theorem act_mul (p q : Equiv.Perm S) (f : Tensor S D) :
    act alt (p * q) f = act alt p (act alt q f) := by
  ext x
  change weight alt (p*q) * f (rowPerm (p*q) x) = weight alt p * (weight alt q *
    f (rowPerm q (rowPerm p x)))
  rw [weight_mul,mul_assoc]
  rfl

theorem act_inner (p : Equiv.Perm S) (f g : Tensor S D) :
    ⟪act alt p f,g⟫_ℂ = ⟪f,act alt p⁻¹ g⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  refine Fintype.sum_equiv (rowPerm p) _ _ ?_
  intro x
  have he : rowPerm p⁻¹ (rowPerm p x) = x := (rowPerm p).symm_apply_apply x
  change g x * star (weight alt p * f (rowPerm p x)) =
    weight alt p⁻¹ * g (rowPerm p⁻¹ (rowPerm p x)) * star (f (rowPerm p x))
  rw [he,weight_inv,star_mul]
  rw [mul_comm (star (f _)),mul_comm (star (weight alt p)) (g x),mul_assoc]

noncomputable def raw (a : ℕ) (s : Finset S) (f : Tensor S D) : Tensor S D :=
  ∑ p ∈ subgroupSlots s, colouring a p • act alt p f

theorem raw_insert (a : ℕ) {i : S} {s : Finset S} (hi : i ∉ s) (f : Tensor S D) :
    (a:ℂ) • raw alt a (insert i s) f = (a:ℂ) • raw alt a s f +
      ∑ j ∈ s, act alt (Equiv.swap i j) (raw alt a s f) := by
  unfold raw
  rw [split_slots hi,smul_add,Finset.smul_sum (s := s)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.smul_sum,map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [map_smul,← act_mul,smul_smul,← colouring_insert a (slot_mem.mp hq _ hi) hne]

theorem raw_gram (a : ℕ) (f : Tensor S D) :
    applyKernel (gram a) f = ((Fintype.card S).factorial : ℂ)⁻¹ • raw false a Finset.univ f := by
  ext x
  let L : Tensor S D →ₗ[ℂ] ℂ :=
    { toFun := fun g => g x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change _ = L (((Fintype.card S).factorial : ℂ)⁻¹ • raw false a Finset.univ f)
  rw [gram_apply,map_smul,raw,map_sum]
  have hu : subgroupSlots (Finset.univ : Finset S) = Finset.univ := by ext p; simp [slot_mem]
  rw [hu]
  refine congrArg (((Fintype.card S).factorial : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  change _ = colouring a q * (weight false q * f (rowPerm q x))
  simp [weight]

#print axioms raw_insert
#print axioms raw_gram
end PriorCheck.Slot
