import Digits
import Isolated
import Filters
import BudgetMask

/- Isolated products at a selected lag. No assumption of statistical
independence or a preassigned number of products is required. -/
open Finset Filler Digits Lower
namespace DigitLink

variable {M D K : ℕ} {R S : Finset (Coord D)}
variable {A : Finset ℤ} {h : ℕ} {l r t z i j a : ℤ}

theorem good_colours (hm : 10 ≤ M) (ht : 10 ∣ M) (hd : D=6*M+6)
    (hc : BudgetMask.Colours D R S) : Good M D R S :=
  ⟨hm,ht,hd,hc.1,hc.2.1,hc.2.2.2.2.1⟩

def endpoint (D : ℕ) (l r x : ℤ) : Site :=
  (l+plusDigit D x,r+plusDigit D x)

/-- Local containment, restricted to the one-step neighborhoods of the
designated endpoints. The shift v may be any integer. -/
def Local (A : Finset ℤ) (M K : ℕ) (R S : Finset (Coord D)) (l r : ℤ) : Prop :=
  ∀ x ∈ X M, ∀ y ∈ A,
    (|l+plusDigit D x-y| ≤ 1 →
      ∃ v b f : ℤ, Rfull M K R b ∧ f ∈ F D ∧ y=l+(p D*v+b+f)) ∧
    (|r+plusDigit D x-y| ≤ 1 →
      ∃ v s g : ℤ, Sfull M K S s ∧ g ∈ G ∧ y=r+(p D*v+s+g))

theorem isolated_count (H : Good M D R S)
    (eq : bin A h = (X M).image (endpoint D l r))
    (loc : Local A M K R S l r) :
    Lower.Isolated A h ∧ (bin A h).card = M-2 := by
  constructor
  · intro q hq y hy
    rw [eq] at hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨left,right⟩ := loc x hx y hy
    simp only [endpoint]
    constructor
    · intro near
      obtain ⟨v,b,f,hb,hf,rfl⟩ := left near.le
      have pre : |p D*0+plusDigit D x-(p D*v+b+f)| ≤ 1 := by
        rw [mul_zero,zero_add,abs_le]
        have := abs_le.mp near.le
        omega
      have e := plus_isolated_left H hx hb hf pre
      rw [mul_zero,zero_add] at e
      rw [e,sub_self,abs_zero] at near
      omega
    · intro near
      obtain ⟨v,s,g,hs,hg,rfl⟩ := right near.le
      have pre : |p D*0+plusDigit D x-(p D*v+s+g)| ≤ 1 := by
        rw [mul_zero,zero_add,abs_le]
        have := abs_le.mp near.le
        omega
      have e := plus_isolated_right H hx hs hg pre
      rw [mul_zero,zero_add] at e
      rw [e,sub_self,abs_zero] at near
      omega
  rw [eq,card_image_of_injOn,X_card H.big]
  intro x hx y hy e
  have u := congrArg Prod.fst e
  simp only [endpoint] at u
  exact plus_separated H hx hy (abs_le.mpr (by omega))

/-- Origin of ordinary plus endpoints in the two translated V₁,V₂ groups.
The left origin includes the two coarse labels. -/
def lifted (D K : ℕ) (l c z : ℤ) (w : Solution) : Site :=
  (l+w.b+w.f, c+w.s+n D K*z*w.i+n D K*w.j+w.g)

lemma lifted_code (D K : ℕ) (l c t z i j x : ℤ) :
    lifted D K l c z (code D t i j x) =
      endpoint D l (c+rare D K t z i j) x := by
  refine Prod.ext ?_ ?_ <;> simp only [lifted,code,endpoint,rare,plusDigit] <;> ring

/-- The orientation restriction is only imposed on pairs actually at h.
The other direction requires membership in the ruler for valid low digits. -/
def Supported (A : Finset ℤ) (M K : ℕ) (R S : Finset (Coord D))
    (l c z a : ℤ) (h : ℕ) : Prop :=
  ((h:ℤ) = c+a-l) ∧
  (∀ q ∈ bin A h, ∃ w, valid M K R S z a w ∧ q = lifted D K l c z w) ∧
  ∀ w, valid M K R S z a w →
    (lifted D K l c z w).1 ∈ A ∧ (lifted D K l c z w).2 ∈ A

variable {c : ℤ}

theorem bin_eq (H : Good M D R S) (ht : 0 ≤ t) (ht' : t < K)
    (hi : 0 ≤ i) (hi' : i < 5) (hj : 0 ≤ j) (hj' : j < z)
    (hs : Supported A M K R S l c z (rare D K t z i j) h) :
    bin A h = (X M).image (endpoint D l (c+rare D K t z i j)) := by
  obtain ⟨e,restrict',include'⟩ := hs
  ext q
  constructor
  · intro hq
    obtain ⟨w,hw,rfl⟩ := restrict' q hq
    obtain ⟨x,hx,rfl⟩ := only_code H ht ht' hi hi' hj hj' hw
    exact mem_image.mpr ⟨x,hx,(lifted_code _ _ _ _ _ _ _ _ _).symm⟩
  · intro hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have u := include' _ (valid_code H ht ht' hi hi' hj hj' hx)
    rw [lifted_code] at u
    simp only [bin,pairs,mem_filter,mem_product,lag,endpoint] at u ⊢
    exact ⟨⟨u,by omega⟩,by omega⟩

theorem exact_selected (H : Good M D R S) (ht : 0 ≤ t) (ht' : t < K)
    (hi : 0 ≤ i) (hi' : i < 5) (hj : 0 ≤ j) (hj' : j < z)
    (hs : Supported A M K R S l c z (rare D K t z i j) h)
    (hl : Local A M K R S l (c+rare D K t z i j)) (hh : 0 < h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Lower.Isolated A h ∧ (bin A h).card = M-2 ∧
      Lower.Optimal A δ h (1/((M:ℝ)-2)) := by
  have e := bin_eq H ht ht' hi hi' hj hj' hs
  obtain ⟨ha,hb⟩ := isolated_count H e hl
  refine ⟨ha,hb,?_⟩
  have hm := H.big
  have opt := isolated_exact ha hh hδ hδ' (by omega)
  rw [hb,Nat.cast_sub (show 2 ≤ M by omega)] at opt
  simpa using opt

#print axioms good_colours
#print axioms isolated_count
#print axioms lifted_code
#print axioms bin_eq
#print axioms exact_selected

def left_group (M K : ℕ) (R : Finset (Coord D)) (l y : ℤ) : Prop :=
  ∃ b f : ℤ, Rfull M K R b ∧ f ∈ F D ∧ y=l+b+f

def right_group (M K : ℕ) (S : Finset (Coord D)) (c z y : ℤ) : Prop :=
  ∃ s g I J : ℤ, Sfull M K S s ∧ g ∈ G ∧ 0 ≤ I ∧ I < 5 ∧
    0 ≤ J ∧ J < z ∧ y=c+s+n D K*z*I+n D K*J+g

/-- A clean pair of coarse groups. Only the coarse windows of the
two endpoints are prescribed for all products at h. No restriction
to special low digits, recovery of i,j or pair count is assumed. -/
structure Windows (A : Finset ℤ) (M K : ℕ) (R S : Finset (Coord D))
    (l c z : ℤ) (h : ℕ) : Prop where
  cover : ∀ q ∈ bin A h, l ≤ q.1 ∧ q.1 < l+n D K ∧
    c ≤ q.2 ∧ q.2 < c+5*z*n D K
  left : ∀ y ∈ A, l ≤ y → y < l+n D K → left_group M K R l y
  right : ∀ y ∈ A, c ≤ y → y < c+5*z*n D K → right_group M K S c z y
  buildL : ∀ y, left_group M K R l y → y ∈ A
  buildR : ∀ y, right_group M K S c z y → y ∈ A

theorem windows_supported (hw : Windows A M K R S l c z h)
    (eq : (h:ℤ)=c+a-l) : Supported A M K R S l c z a h := by
  refine ⟨eq,?_,?_⟩
  · rintro ⟨y,w⟩ hq
    obtain ⟨a₁,a₂,a₃,a₄⟩ := hw.cover _ hq
    simp only [bin,pairs,mem_filter,mem_product,lag] at hq
    obtain ⟨b,f,hb,hf,y'⟩ := hw.left y hq.1.1.1 a₁ a₂
    obtain ⟨s,g,I,J,hs,hg,hI,hI',hJ,hJ',w'⟩ := hw.right w hq.1.1.2 a₃ a₄
    refine ⟨⟨b,s,f,g,I,J,0⟩,
      ⟨hb,hs,hf,hg,hI,hI',hJ,hJ',?_⟩,Prod.ext y' w'⟩
    dsimp
    rw [mul_zero]
    omega
  intro q hq
  obtain ⟨hb,hs,hf,hg,hI,hI',hJ,hJ',_⟩ := hq
  exact ⟨hw.buildL _ ⟨_,_,hb,hf,rfl⟩,hw.buildR _ ⟨_,_,_,_,hs,hg,hI,hI',hJ,hJ',rfl⟩⟩

lemma rare_bounds (H : Good M D R S)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) :
    p D ≤ n D K ∧ 0 ≤ rare D K t z i j ∧
    rare D K t z i j+p D ≤ 5*z*n D K := by
  have hp : 0 < p D := by have := H.eq; unfold p;omega
  have hn : 0 < n D K := mul_pos hp (by omega)
  have hz : 0 < z := by omega
  have h1 := mul_le_mul_of_nonneg_left (show t+1 ≤ (K:ℤ) by omega) hp.le
  have h2 := mul_le_mul_of_nonneg_left (show j+1 ≤ z by omega) hn.le
  have h3 := mul_le_mul_of_nonneg_left (show i ≤ 4 by omega) (mul_nonneg hn.le hz.le)
  have h4 : p D*t+p D ≤ n D K := by unfold n; linarith only [h1]
  have ht₀ := mul_nonneg hp.le ht
  refine ⟨by linarith only [ht₀,h4],?_,?_⟩
  · unfold rare
    positivity
  unfold rare
  linarith only [h2,h3,h4]

theorem windows_local (H : Good M D R S) (hw : Windows A M K R S l c z h)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) :
    Local A M K R S l (c+rare D K t z i j) := by
  obtain ⟨a₁,a₂,a₃⟩ := rare_bounds H ht ht' hi hi' hj hj'
  intro x hx y hy
  obtain ⟨b₁,b₂⟩ := special_bounds H hx
  have hd := H.eq
  have b₃ : plusDigit D x+1 < p D := by unfold p; omega
  constructor
  · intro near
    rw [abs_le] at near
    obtain ⟨b,f,hb,hf,he⟩ := hw.left y hy (by omega) (by omega)
    exact ⟨0,b,f,hb,hf,by rw [mul_zero];omega⟩
  intro near
  rw [abs_le] at near
  obtain ⟨s,g,I,J,hs,hg,_,_,_,_,he⟩ := hw.right y hy (by omega) (by omega)
  refine ⟨(K:ℤ)*(z*I+J)-(t+K*(z*i+j)),s,g,hs,hg,?_⟩
  rw [he]
  unfold rare n
  ring

theorem windows_count (H : Good M D R S) (hw : Windows A M K R S l c z h)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) (eq : (h:ℤ)=c+rare D K t z i j-l) :
    Lower.Isolated A h ∧ (bin A h).card = M-2 := by
  have e := bin_eq H ht ht' hi hi' hj hj' (windows_supported hw eq)
  exact isolated_count H e (windows_local H hw ht ht' hi hi' hj hj')

theorem windows_optimal (H : Good M D R S) (hw : Windows A M K R S l c z h)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) (eq : (h:ℤ)=c+rare D K t z i j-l)
    (hh : 0 < h) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Lower.Optimal A δ h (1/((M:ℝ)-2)) :=
  (exact_selected H ht ht' hi hi' hj hj' (windows_supported hw eq)
    (windows_local H hw ht ht' hi hi' hj hj') hh hδ hδ').2.2

#print axioms windows_supported
#print axioms rare_bounds
#print axioms windows_local
#print axioms windows_count
#print axioms windows_optimal

theorem fit_of_run (H : Good M D R S) {B : Finset ℤ}
    (run : ∀ x ∈ X M, l+x ∈ B ∧ r+x ∈ B)
    (eq : (h:ℤ)=r-l) :
    ∃ center : ℤ, ∀ k ∈ Filters.win ((M:ℤ)/4),
      center+k ∈ B ∧ center+(h:ℤ)+k ∈ B := by
  refine ⟨l+(M:ℤ)/2,?_⟩
  intro k hk
  obtain ⟨kl,ku⟩ := Rectangle.mem_seg.mp hk
  obtain ⟨b₁,b₂⟩ := run _ (reflected_run H (k:=k) (by rw [abs_lt]; omega))
  rw [show l+(M:ℤ)/2+k=l+((M:ℤ)/2+k) by omega,
      show l+(M:ℤ)/2+(h:ℤ)+k=r+((M:ℤ)/2+k) by omega]
  exact ⟨b₁,b₂⟩

/-- The reflected pair of windows follows already from membership of the
reflected digits for a single common lift of the low solutions. -/
theorem fit_of_digits (H : Good M D R S) {B : Finset ℤ}
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) {L P C v : ℤ}
    (eq : (h:ℤ)=C+rare D K t z i j-(L+P))
    (mem : ∀ w, valid M K R S z (rare D K t z i j) w →
      L+w.b+v-(C+n D K*w.j+w.g) ∈ B ∧ (w.s+n D K*z*w.i)+v-(P+w.f) ∈ B) :
    ∃ center : ℤ, ∀ k ∈ Filters.win ((M:ℤ)/4),
      center+k ∈ B ∧ center+(h:ℤ)+k ∈ B := by
  refine fit_of_run H (l:=L+v-C-n D K*j) (r:=v-P+rare D K t z i j-n D K*j)
    ?_ (by omega)
  intro x hx
  have here := mem _ (valid_code H ht ht' hi hi' hj hj' hx)
  obtain ⟨left,right⟩ := (endpoints D K L P C v t z i j x).2.2
  rw [left,right] at here
  rw [show L+v-C-n D K*j+x=L+v-C+x-n D K*j by omega,
    show v-P+rare D K t z i j-n D K*j+x = v-P+rare D K t z i j+x-n D K*j by omega]
  exact here

#print axioms fit_of_run
#print axioms fit_of_digits
end DigitLink
