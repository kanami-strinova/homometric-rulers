import Bridge

/- Ordered representatives of unordered products, including diagonal terms.
   Variance uses the real Gaussian four-moment kernel. -/
open Finset Joint.Runs
noncomputable section
namespace Lower

abbrev Site := ℤ × ℤ
abbrev Coeff := Site → ℝ

def pairs (S : Finset ℤ) := (S ×ˢ S).filter fun p => p.1 ≤ p.2
def lag (p : Site) := (p.2 - p.1).toNat
def bin (S : Finset ℤ) (h : ℕ) := (pairs S).filter fun p => lag p = h
def indicator (h : ℕ) (p : Site) : ℝ := if lag p = h then 1 else 0
def mean (S : Finset ℤ) (W : Coeff) (h : ℕ) := ∑ p ∈ bin S h, W p
def feasible (S : Finset ℤ) (h : ℕ) (W : Coeff) :=
  ∀ t : ℕ, mean S W t = if t=h then 1 else 0

def cov (δ : ℝ) (p q : Site) :=
  maCov δ p.1 q.1 * maCov δ p.2 q.2 + maCov δ p.1 q.2 * maCov δ p.2 q.1

def cross (S : Finset ℤ) (δ : ℝ) (W Z : Coeff) :=
  ∑ p ∈ pairs S, ∑ q ∈ pairs S, W p * Z q * cov δ p q
def risk (S : Finset ℤ) (δ : ℝ) (W : Coeff) := cross S δ W W

/-- The v3 variational characterization expressed on unordered products. -/
def Optimal (S : Finset ℤ) (δ : ℝ) (h : ℕ) (v : ℝ) :=
  (∃ W : Coeff, feasible S h W ∧ risk S δ W = v) ∧
    ∀ W : Coeff, feasible S h W → v ≤ risk S δ W

theorem bin_card (S : Finset ℤ) (h : ℕ) : (bin S h).card = (starts S h).card := by
  apply card_bij' (fun p _ => p.1) (fun x _ => (x,x+(h:ℤ)))
  · rintro ⟨x,y⟩ hxy
    simp only [bin,pairs,mem_filter,mem_product,lag] at hxy
    have e : x + (h:ℤ) = y := by omega
    exact mem_filter.mpr ⟨hxy.1.1.1,e.symm ▸ hxy.1.1.2⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    simp only [bin,pairs,mem_filter,mem_product,lag]
    exact ⟨⟨⟨h1,h2⟩,by omega⟩,by omega⟩
  · rintro ⟨x,y⟩ hxy
    simp only [bin,pairs,mem_filter,mem_product,lag] at hxy
    exact Prod.ext rfl (show x + (h:ℤ) = y by omega)
  · intros; rfl

theorem cov_sym (δ : ℝ) (p q : Site) : cov δ p q = cov δ q p := by
  have e (i j : ℤ) : maCov δ i j = maCov δ j i := by
    unfold maCov
    rw [abs_sub_comm i j]
    by_cases h : i = j
    · subst j; rfl
    · simp [h,Ne.symm h]
  unfold cov
  rw [e p.1 q.1,e p.2 q.2,e p.1 q.2,e p.2 q.1]
  ring

theorem cross_sym (S : Finset ℤ) (δ : ℝ) (W Z : Coeff) :
    cross S δ W Z = cross S δ Z W := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [cov_sym,mul_comm (W q)]

def sites (S : Finset ℤ) := S ∪ S.image (fun x => x+1)
def channels (S : Finset ℤ) := sites S ×ˢ ({false,true} : Finset Bool)
def weight (δ : ℝ) (a : ℤ × Bool) := if a.2 then δ/4 else (2-δ)/4
def feat (a : ℤ × Bool) (x : ℤ) : ℝ :=
  (if a.1=x then 1 else 0) + if a.1=x+1 then (if a.2 then 1 else -1) else 0

theorem feature_cov {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) (δ : ℝ) {y : ℤ} (hy : y ∈ S) :
    (∑ a ∈ channels S, weight δ a * feat a x * feat a y) = maCov δ x y := by
  have h1 : x ∈ sites S := mem_union_left _ hx
  have h2 : x+1 ∈ sites S := mem_union_right _ (mem_image_of_mem _ hx)
  have h3 : y ∈ sites S := mem_union_left _ hy
  have h4 : y+1 ∈ sites S := mem_union_right _ (mem_image_of_mem _ hy)
  have he : |x-y|=1 ↔ x=y+1 ∨ x+1=y := by
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
    omega
  unfold channels
  rw [sum_product]
  simp only [sum_insert (show false ∉ ({true} : Finset Bool) by decide),sum_singleton]
  simp [weight,feat,mul_add,add_mul,ite_mul,mul_ite,sum_add_distrib,h1,h2,h3,h4,maCov,he]
  split_ifs <;> first | ring1 | omega

variable {α : Type}
def tensor (f : α → ℤ → ℝ) (a b : α) (p : Site) :=
  f a p.1 * f b p.2 + f a p.2 * f b p.1

lemma tensor_identity (I : Finset α) (w : α → ℝ) (f : α → ℤ → ℝ) (p q : Site)
    (K : ℤ → ℤ → ℝ)
    (hk : ∀ x y, K x y = ∑ a ∈ I, w a * f a x * f a y) :
    (∑ a ∈ I, ∑ b ∈ I, w a * w b * (tensor f a b p * tensor f a b q)) =
    2*(K p.1 q.1 * K p.2 q.2 + K p.1 q.2 * K p.2 q.1) := by
  have e : 2*(K p.1 q.1 * K p.2 q.2 + K p.1 q.2 * K p.2 q.1) =
      K p.1 q.1 * K p.2 q.2 + K p.1 q.2 * K p.2 q.1 +
      K p.2 q.2 * K p.1 q.1 + K p.2 q.1 * K p.1 q.2 := by ring
  rw [e]
  simp only [hk,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold tensor
  ring

lemma gram_cov {S : Finset ℤ} (δ : ℝ) {p : Site} (hp : p ∈ pairs S) {q : Site} (hq : q ∈ pairs S) :
    (∑ a ∈ channels S, ∑ b ∈ channels S, weight δ a * weight δ b *
      (tensor feat a b p * tensor feat a b q)) = 2*cov δ p q := by
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨h3,h4⟩ := mem_product.mp (mem_filter.mp hq).1
  rw [tensor_identity (channels S) (weight δ) feat p q
    (fun x y => ∑ a ∈ channels S, weight δ a * feat a x * feat a y) (by intros; rfl)]
  simp only [feature_cov h1 δ h3,feature_cov h1 δ h4,feature_cov h2 δ h3,feature_cov h2 δ h4,cov]

theorem risk_nonneg (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (W : Coeff) :
    0 ≤ risk S δ W := by
  have pos : 0 ≤ ∑ a ∈ channels S, ∑ b ∈ channels S, weight δ a * weight δ b *
      (∑ p ∈ pairs S, W p * tensor feat a b p)^2 := by
    have nn (a : ℤ × Bool) : 0 ≤ weight δ a := by unfold weight; split <;> linarith
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (nn a) (nn b)) (sq_nonneg _)
  have e : 2*risk S δ W = ∑ a ∈ channels S, ∑ b ∈ channels S, weight δ a * weight δ b *
      (∑ p ∈ pairs S, W p * tensor feat a b p)^2 := by
    unfold risk cross
    simp only [sq,sum_mul,mul_sum]
    conv_rhs =>
      arg 2; ext a; rw [sum_comm]
    rw [sum_comm (s:=channels S)]
    apply sum_congr rfl
    intro p hp
    conv_rhs =>
      arg 2; ext a; rw [sum_comm]
    rw [sum_comm (s:=channels S)]
    apply sum_congr rfl
    intro q hq
    rw [← mul_assoc,mul_comm (2:ℝ),mul_assoc,← gram_cov δ hp hq]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  linarith

#print axioms bin_card
#print axioms feature_cov
#print axioms gram_cov
#print axioms risk_nonneg
end Lower

