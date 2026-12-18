import Experiment
import Mathlib.Data.Fintype.Prod
namespace AllMean
open Finset

variable {s b : ℕ} {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
def replaceAt (i : Fin s) :
    ((Fin s → Ω) × Ω) ≃ ((Fin s → Ω) × Ω) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype Ω] in
lemma weight_update (v : Ω → ℝ) (i : Fin s) (z : Ω) (x : Fin s → Ω) :
    v (x i) * base v (Function.update x i z) = v z * base v x := by
  unfold base
  rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => v (x j)) (mem_univ i)]
  rw [Function.update_self, ← mul_assoc, ← mul_assoc,mul_comm (v (x i))]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma resample {v : Ω → ℝ} (hv : ∑ z, v z = 1) (i : Fin s) (f : (Fin s → Ω) → ℝ) :
    ∑ x, base v x * f x =
    ∑ x, base v x * (∑ z, v z * f (Function.update x i z)) := by
  let g : ((Fin s → Ω) × Ω) → ℝ := fun p => v p.2 * base v p.1 * f p.1
  let t : ((Fin s → Ω) × Ω) → ℝ := fun p =>
      base v p.1 * (v p.2 * f (Function.update p.1 i p.2))
  have ht : ∑ p, t p = ∑ p, g p := by
    apply Fintype.sum_equiv (replaceAt i)
    intro p
    dsimp [t,g,replaceAt]
    rw [weight_update]
    ring
  simp only [← univ_product_univ,sum_product] at ht
  simp only [t,g,← sum_mul,hv,one_mul,← mul_sum] at ht
  exact ht.symm

theorem tensor_lower {v : Ω → ℝ} (hv : ∑ z, v z = 1) (hn : ∀ z, 0 ≤ v z)
    {Y : Type} (obs : Ω → Y) (lossFn : Ω → (Fin b → ℝ) → ℝ) (r : ℝ)
    (h : ∀ g : Y → Fin b → ℝ, r ≤ ∑ z, v z * lossFn z (g (obs z)))
    (est : (Fin s → Y) → Fin s → Fin b → ℝ) :
    (s:ℝ) * r ≤ ∑ x : Fin s → Ω, base v x *
      (∑ i, lossFn (x i) (est (fun j => obs (x j)) i)) := by
  simp_rw [mul_sum]
  rw [sum_comm,show (s:ℝ)*r = ∑ _ : Fin s, r by simp]
  apply sum_le_sum
  intro i _
  rw [resample hv i (fun x => lossFn (x i) (est (fun j => obs (x j)) i))]
  calc
    _ = ∑ x : Fin s → Ω, base v x * r := by rw [← sum_mul,total_base hv,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun j _ => hn _))
      let g : Y → Fin b → ℝ := fun y =>
        est (Function.update (fun j => obs (x j)) i y) i
      refine (h g).trans_eq ?_
      apply sum_congr rfl
      intro z _
      have he : (fun j => obs (Function.update x i z j)) =
          Function.update (fun j => obs (x j)) i (obs z) := by
        funext j
        by_cases hj : j=i
        · subst j; rw [Function.update_self,Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      rw [Function.update_self,he]

variable {α : Type} [DecidableEq α]
abbrev Trial (b : ℕ) (α : Type) := Fin b × (Fin b → α)

noncomputable def joint (w : α → ℝ) (e : α) (p : Trial b α) :=
  (1/(b:ℝ)) * pmf w e p.1 p.2

variable [Fintype α]
lemma joint_total {w : α → ℝ} (hw : ∑ a, w a = 1) (e : α) (hb : 2 ≤ b) :
    ∑ z : Trial b α, joint w e z = 1 := by
  unfold joint
  rw [← univ_product_univ,sum_product]
  simp_rw [← mul_sum,total hw]
  simp [show (b:ℝ) ≠ 0 by positivity]

theorem many_blocks {w : α → ℝ} (hn : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1)
    (e : α) (he : (b:ℝ)*w e=1) (hb : 2 ≤ b) (h : ℝ)
    (est : (Fin s → Fin b → α) → Fin s → Fin b → ℝ) :
    (s:ℝ) * (h^2/4) ≤ ∑ x : Fin s → Trial b α, base (joint w e) x *
      (∑ i, loss h (est (fun j => (x j).2) i) (x i).1) := by
  have hp : (0:ℝ) < b := by positivity
  have hnn : ∀ p : Trial b α, 0 ≤ joint w e p := by
    intro p
    unfold joint pmf
    apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro j _
    split
    · split <;> norm_num
    · exact hn _
  refine tensor_lower (joint_total hw e hb) hnn Prod.snd
    (fun z a => loss h a z.1) (h^2/4) ?_ est
  intro g
  unfold joint
  rw [← univ_product_univ,sum_product]
  simp_rw [mul_assoc, ← mul_sum]
  rw [one_div,le_inv_mul_iff₀ hp]
  exact block_lower hn hw e he hb h g

#print axioms many_blocks
end AllMean



