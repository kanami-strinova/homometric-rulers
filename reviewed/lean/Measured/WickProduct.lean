import WickOne
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I : Type} {E : Fn I → ℝ} {f g : Fn I}

lemma poly_prod {J : Type} (S : Finset J) (F : J → Fn I) (p : ∀ j, Poly (F j)) :
    Poly (fun x => ∏ j ∈ S, F j x) := by
  induction S using Finset.induction_on with
  | empty => simpa using Poly.const (I:=I) 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (p i).mul ih

lemma poly_sum {J : Type} (S : Finset J) (F : J → Fn I) (p : ∀ j, Poly (F j)) :
    Poly (fun x => ∑ j ∈ S, F j x) := by
  induction S using Finset.induction_on with
  | empty => simpa using Poly.const (I:=I) 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (p i).add ih

lemma sum_E {J : Type} (e : ProductMoments E) (S : Finset J) (F : J → Fn I)
    (p : ∀ j, Poly (F j)) : E (fun x => ∑ j ∈ S, F j x) = ∑ j ∈ S, E (F j) := by
  induction S using Finset.induction_on with
  | empty => simp [e.const]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [e.add (p i) (poly_sum S F p),ih]

lemma restrict_free (F : I → ℝ → ℝ) (p : ∀ j, Poly (fun x : I → ℝ => F j (x j)))
    (S : Finset I) (i : I) (hi : i ∉ S) :
    Free i (fun x => ∏ j ∈ S, F j (x j)) := by
  refine ⟨poly_prod S _ p,fun x y e => ?_⟩
  apply prod_congr rfl
  intro j hj
  rw [e _ (ne_of_mem_of_not_mem hj hi)]

lemma tensor_E (e : ProductMoments E) (F : I → ℝ → ℝ) (w : I → ℝ)
    (p : ∀ j, Poly (fun x : I → ℝ => F j (x j)))
    (h : ∀ j (c : Fn I), Free j c → E (fun x => F j (x j)*c x) = w j * E c)
    (S : Finset I) : E (fun x => ∏ j ∈ S, F j (x j)) = ∏ j ∈ S, w j := by
  induction S using Finset.induction_on with
  | empty => simp [e.const]
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    rw [h _ _ (restrict_free F p S i hi),ih]

variable [Fintype I]
abbrev Idx (I : Type) := I → ℕ
def Wp (s : ℝ) (a : Idx I) (x : I → ℝ) := ∏ i, W s (a i) (x i)
def mon (a : Idx I) (x : I → ℝ) := ∏ i, x i ^ a i
def fac (a : Idx I) : ℝ := ∏ i, ((a i).factorial : ℝ)
def degree (a : Idx I) := ∑ i, a i
def obs (y : I → ℝ) (s : ℝ) (x : I → ℝ) := fun i => y i + s*x i

lemma fac_pos (a : Idx I) : 0 < fac a := by
  exact prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)

lemma poly_Wp (s : ℝ) (a : Idx I) : Poly (Wp s a) :=
  poly_prod univ _ (fun i => poly_W s (a i) (Poly.coord i))

theorem inverse_monomial (e : ProductMoments E) (s : ℝ) (a : Idx I) (y : I → ℝ) :
    E (fun x => Wp s a (obs y s x)) = mon a y := by
  exact tensor_E e (fun i z => W s (a i) (y i+s*z)) (fun i => y i ^ a i)
    (fun i => poly_W s (a i) ((Poly.const _).add ((Poly.const _).mul (.coord i))))
    (fun i _ p => wicker e s (y i) (a i) p) univ

theorem gram_product (e : ProductMoments E) (a b : Idx I) :
    E (fun x => Wp 1 a x * Wp 1 b x) = if a=b then fac a else 0 := by
  have t := tensor_E e (fun i z => W 1 (a i) z * W 1 (b i) z)
    (fun i => if a i=b i then ((a i).factorial : ℝ) else 0)
    (fun i => (poly_W _ _ (.coord i)).mul (poly_W _ _ (.coord i)))
    (fun i c p => by simp only [mul_assoc,gram e (a i) (b i) p,ite_mul,zero_mul]) univ
  simp only [prod_mul_distrib] at t
  unfold Wp
  rw [t]
  by_cases eq : a=b
  · subst b; simp [fac]
  · rw [if_neg eq]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by by_contra! no; exact eq (funext no)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma unit_Wp (x : I → ℝ) : Wp 1 0 x = 1 := by simp [Wp,W]

lemma center (e : ProductMoments E) (a : Idx I) :
    E (Wp 1 a) = if a=0 then 1 else 0 := by
  have h := gram_product e a 0
  simp only [unit_Wp,mul_one] at h
  rw [h]
  split
  next e => subst a; simp [fac]
  next => rfl

#print axioms inverse_monomial
#print axioms gram_product
end PriorCheck.Wick