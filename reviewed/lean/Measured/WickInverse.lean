import WickBasis
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I : Type} [Fintype I] {E : Fn I → ℝ} {S : Finset (Idx I)} {s : ℝ}

lemma fourier (e : ProductMoments E) (S : Finset (Idx I)) (c : Idx I → ℝ) (a : Idx I) :
    E (fun x => comb S c 1 x*Wp 1 a x) = if a ∈ S then c a * fac a else 0 := by
  simp only [comb,sum_mul,mul_assoc]
  rw [sum_E e S (fun b x => c b*(Wp 1 b x * Wp 1 a x))
    (fun b => (Poly.const _).mul ((poly_Wp 1 b).mul (poly_Wp 1 a)))]
  simp only [fun b => e.scale (c b) ((poly_Wp 1 b).mul (poly_Wp 1 a)),gram_product e,
    mul_ite,mul_zero,sum_ite_eq']

lemma mean_comb (e : ProductMoments E) (z : (0 : Idx I) ∈ S) (c : Idx I → ℝ) :
    E (comb S c 1) = c 0 := by
  simpa [unit_Wp,z,fac] using fourier e S c 0

lemma square (e : ProductMoments E) (S : Finset (Idx I)) (c : Idx I → ℝ) :
    E (fun x => (comb S c 1 x)^2) = ∑ a ∈ S, c a ^ 2 * fac a := by
  have r : (fun x => (comb S c 1 x)^2) =
      fun x => ∑ a ∈ S, c a * (comb S c 1 x * Wp 1 a x) := by
    funext x
    rw [sq]
    conv => lhs; rhs; unfold comb
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [r,sum_E e S (fun a x => c a * (comb S c 1 x * Wp 1 a x))
    (fun a => (Poly.const _).mul ((poly_comb S c 1).mul (poly_Wp 1 a)))]
  exact sum_congr rfl fun a ha => by
    rw [e.scale _ ((poly_comb S c 1).mul (poly_Wp 1 a)),fourier e,if_pos ha]
    ring

theorem variance (e : ProductMoments E) (z : (0 : Idx I) ∈ S) (c : Idx I → ℝ) :
    E (fun x => (comb S c 1 x - E (comb S c 1))^2) =
      ∑ a ∈ S.erase 0, c a ^ 2 * fac a := by
  rw [mean_comb e z,← square e]
  congr 1
  funext x
  unfold comb
  rw [← add_sum_erase S (fun a => c a * Wp 1 a x) z,unit_Wp]
  ring

lemma mon_scale (a : Idx I) (h : I → ℝ) (s : ℝ) :
    mon a (fun i => h i / s) = mon a h / s^degree a := by
  simp only [mon,degree,div_pow,prod_div_distrib,prod_pow_eq_pow_sum]

def Estimate (Q T : Fn I) (s : ℝ) :=
  ∀ (E : Fn I → ℝ), ProductMoments E → ∀ y, E (fun x => T (obs y s x)) = Q y

theorem translated {Q T : Fn I} (hs : 0 < s) (t : Poly T) (h : Estimate Q T s)
    (y : I → ℝ) :
    ∃ (S : Finset (Idx I)) (c : Idx I → ℝ), (0 : Idx I) ∈ S ∧
      (∀ h : I → ℝ, Q (y+h) = ∑ a ∈ S, c a * mon a h) ∧
      ∀ E : Fn I → ℝ, ProductMoments E →
        E (fun x => (T (obs y s x) - Q y)^2) =
          ∑ a ∈ S.erase 0, fac a * s^(2*degree a) * (c a)^2 := by
  obtain ⟨S,c,z,eq⟩ := represent (span 1 (poly_obs t y s))
  refine ⟨S,fun a => c a / s ^ degree a,z,?_,?_⟩
  · intro u
    obtain ⟨A,e⟩ := product_exists I
    have r (x : I → ℝ) : T (obs (y+u) s x) =
        comb S c 1 (obs (fun i => u i / s) 1 x) := by
      rw [← eq]
      congr 1
      funext i
      simp only [obs,Pi.add_apply]
      field_simp
      ring
    rw [← h A e (y+u)]
    simp only [r]
    rw [inverse_comb e]
    unfold comb
    exact sum_congr rfl fun a _ => by rw [Wp0,mon_scale];ring
  · intro A e
    rw [← h A e y,eq]
    have eq' : ∀ x, T (obs y s x) = comb S c 1 x := fun x => congrFun eq x
    simp only [eq']
    rw [variance e z]
    exact sum_congr rfl fun a _ => by
      rw [Nat.mul_comm 2,pow_mul]
      field_simp
      ring

/-- The statistic is chosen before both the unknown centre and the
    expectation functional. Each Taylor representation is valid for
    all displacements, and the coefficient norm gives the exact variance. -/
theorem polynomial_inverse {Q : Fn I} (hs : 0 < s) (p : Poly Q) :
    ∃ T : Fn I, Poly T ∧ Estimate Q T s ∧
      ∀ y, ∃ (S : Finset (Idx I)) (c : Idx I → ℝ), (0 : Idx I) ∈ S ∧
      (∀ h : I → ℝ, Q (y+h) = ∑ a ∈ S, c a * mon a h) ∧
      ∀ E : Fn I → ℝ, ProductMoments E →
        E (fun x => (T (obs y s x) - Q y)^2) =
          ∑ a ∈ S.erase 0, fac a * s^(2*degree a) * (c a)^2 := by
  obtain ⟨S,c,_,rfl⟩ := represent (span 0 p)
  have h : Estimate (comb S c 0) (comb S c s) s := fun _ e => inverse_comb e S c s
  exact ⟨_,poly_comb S c s,h,translated hs (poly_comb S c s) h⟩

#print axioms variance
#print axioms polynomial_inverse
end PriorCheck.Wick