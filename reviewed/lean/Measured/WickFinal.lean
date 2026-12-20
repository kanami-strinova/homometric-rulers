import WickTensor
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I J : Type} [Fintype I] {s : ℝ}
abbrev Tensors (I : Type) := ∀ j, Word I j → ℝ
def Taylor (Q : Fn I) (y : I → ℝ) (D : Finset ℕ) (A : Tensors I) :=
  (∀ j ∈ D, 0 < j) ∧
  (∀ j (w : Word I j) (u : Equiv.Perm (Fin j)), A j (w ∘ u) = A j w) ∧
  ∀ h, Q (y+h) = Q y + ∑ j ∈ D, ∑ w, A j w * ∏ k, h (w k)

def cost (D : Finset ℕ) (A : Tensors I) (s : ℝ) :=
  ∑ j ∈ D, (j.factorial:ℝ) * s^(2*j) * ∑ w, (A j w)^2

lemma taylor_reduce {Q : Fn I} {y : I → ℝ} {S : Finset (Idx I)} {c : Idx I → ℝ}
    (z : (0 : Idx I) ∈ S) (u : ∀ h, Q (y+h) = ∑ a ∈ S, c a * mon a h) :
    Taylor Q y ((S.erase 0).image degree) (tensor (S.erase 0) c) := by
  refine ⟨?_,fun _ _ _ => tensor_symm _ _ _ _,?_⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact pos_deg _ (mem_erase.mp ha).1
  have zero : Q y = c 0 := by
    have r := u 0
    rw [add_zero,← add_sum_erase S (fun a => c a * mon a 0) z,sum_eq_zero
      (fun a ha => by rw [mon_zero a (mem_erase.mp ha).1,mul_zero]),add_zero] at r
    simpa [mon] using r
  intro h
  rw [tensor_contract,u h,zero,← add_sum_erase S (fun a => c a*mon a h) z]
  simp [mon]

theorem scalar_inverse {Q : Fn I} (hs : 0 < s) (q : Poly Q) :
    ∃ T : Fn I, Poly T ∧ Estimate Q T s ∧
    ∀ y, ∃ D A, Taylor Q y D A ∧ ∀ E : Fn I → ℝ, ProductMoments E →
      E (fun x => (T (obs y s x) - Q y)^2) = cost D A s := by
  obtain ⟨T,p,e,v⟩ := polynomial_inverse hs q
  refine ⟨T,p,e,fun y => ?_⟩
  obtain ⟨S,c,z,u,a⟩ := v y
  refine ⟨_,_,taylor_reduce z u,?_⟩
  intro E m
  rw [a E m,cost,tensor_energy]

variable [Fintype J]
/-- A common polynomial rule for all translated observations. Coordinate tensors are
    symmetric and contracted over *ordered* words. Scalar output is the case J=Unit.
    Squared loss agrees exactly with the weighted Hilbert-Schmidt cost. -/
theorem vector_inverse (hs : 0 < s) (Q : J → Fn I) (q : ∀ j, Poly (Q j)) :
    ∃ T : J → Fn I, (∀ j, Poly (T j) ∧ Estimate (Q j) (T j) s) ∧
    ∀ y, ∃ (D : J → Finset ℕ) (A : J → Tensors I),
      (∀ j, Taylor (Q j) y (D j) (A j)) ∧
      ∀ E : Fn I → ℝ, ProductMoments E →
        E (fun x => ∑ j, (T j (obs y s x) - Q j y)^2) =
          ∑ j, cost (D j) (A j) s := by
  choose T p unbiased exactVar using (fun j => scalar_inverse hs (q j))
  refine ⟨T,fun j => ⟨p j,unbiased j⟩,fun y => ?_⟩
  choose D A tay v using (fun j => exactVar j y)
  refine ⟨D,A,tay,?_⟩
  intro E e
  rw [sum_E e univ (fun j x => (T j (obs y s x)-Q j y)^2)
    (fun j => (sub_poly (poly_obs (p j) y s) (.const _)).pow 2)]
  exact sum_congr rfl fun j _ => v j E e

#print axioms scalar_inverse
#print axioms vector_inverse
end PriorCheck.Wick