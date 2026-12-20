import StripBound
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape
variable {b r n k j : ℕ}

abbrev Cell (mu : Fin b → ℕ) := Σ i : Fin b, Fin (mu i)
def row (mu : Fin b → ℕ) (x : Cell mu) := x.1
def col (mu : Fin b → ℕ) (x : Cell mu) := x.2.val

lemma cell_card (mu : Fin b → ℕ) : Fintype.card (Cell mu) = area mu := by
  simp [Cell,Fintype.card_sigma,area]

lemma left (mu : Fin b → ℕ) : ClosedLeft (fun i => (row mu i).val) (col mu) := by
  intro i c hc
  exact ⟨⟨i.1,⟨c,hc.trans i.2.isLt⟩⟩,rfl,rfl⟩

def boxesProd (mu : Fin b → ℕ) (N : ℕ) := ∏ i : Cell mu, (N + col mu i)

lemma fin_prod (N : ℕ) (g : ℕ → ℕ) : (∏ j : Fin N, g j.val) = ∏ j ∈ range N, g j := by
  have e : univ.image (Fin.val : Fin N → ℕ) = range N := by
    ext j
    simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨by rintro ⟨i,rfl⟩; exact i.isLt,fun h => ⟨⟨j,h⟩,rfl⟩⟩
  rw [←e,prod_image Fin.val_injective.injOn]

lemma split_prod (mu : Fin b → ℕ) (N : ℕ) :
    boxesProd mu N = ∏ i, ∏ j ∈ range (mu i), (N+j) := by
  unfold boxesProd
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun i _ => fin_prod _ (fun j => N+j)

lemma main_product {mu xi : Fin b → ℕ} (h : ∀ i, mu i ≤ xi i ∧ xi i ≤ mu i + n)
    (eq : j + area mu = area xi) :
    boxesProd xi n ≤ (2*n)^j * boxesProd mu (2*n) := by
  have e : ∑ i, (xi i - mu i) = j := by
    have add : ∑ i, ((xi i - mu i)+mu i) = area xi :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (h i).1
    rw [sum_add_distrib] at add
    unfold area at *
    omega
  rw [split_prod,split_prod,←e,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro i _
  have hi := h i
  let t := xi i - mu i
  have eqt : xi i = t + mu i := (Nat.sub_add_cancel hi.1).symm
  change _ ≤ (2*n)^t * _
  rw [eqt,prod_range_add]
  apply Nat.mul_le_mul
  · rw [←card_range t,←prod_const]
    simp only [card_range]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro u hu
    have := mem_range.mp hu
    omega
  · refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro u _
    omega

lemma upper_content (xi : Fin b → ℕ) (n : ℕ) :
    content n (fun z => (row xi z).val) (col xi) ≤ boxesProd xi n := by
  unfold boxesProd content
  rw [Nat.cast_prod]
  apply prod_le_prod (by intros; positivity)
  intro i _
  exact_mod_cast Nat.sub_le _ _

lemma rise_aux (a l : ℕ) :
    (a.ascFactorial l:ℝ) ≤ l.factorial * 2^ (a+l) := by
  have h : a.ascFactorial l ≤ (a+1).ascFactorial l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (choose_bound (by omega)) (by positivity)

theorem weighted_diagram (mu : Fin b → ℕ)
    (h : ∀ i : Cell mu, (row mu i).val < r ∨ col mu i < r)
    (stop : n*r ≤ 32*k) (sq : r*r ≤ k) (size : area mu ≤ k) :
    dimension (row mu) (col mu) * boxesProd mu (2*n) ≤
      (area mu).factorial * ((2:ℝ)^131)^k := by
  have base := weighted_count _ _ h (left mu) (2*n) (area mu)
  unfold dimension
  rw [cell_card,← Nat.cast_mul]
  refine (Nat.cast_le.mpr base).trans ((rise_aux _ _).trans ?_)
  rw [←pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [show 2*r*(2*n+r)=4*(n*r)+2*(r*r) by ring]
  omega

#print axioms main_product
#print axioms weighted_diagram
end PriorCheck.Branch