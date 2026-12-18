import Isolated
import RowBound

open Finset Joint.Runs
noncomputable section
namespace Filters

def win (w : ℤ) := Rectangle.seg (1-w) (w-1)

def b (w i : ℤ) : ℝ := ((max 0 (w-|i|) : ℤ) : ℝ)

def B (w : ℤ) := ∑ i ∈ win w, b w i ^ 2

def covariance (w h : ℤ) (δ : ℝ) :=
  ∑ i ∈ win w, b w i * ∑ j ∈ win w, b w j * corr δ (i-j-h)

lemma atZero {w : ℤ} (hw : 1 ≤ w) : b w 0 = w := by
  simp [b,max_eq_right (show 0 ≤ w by omega)]

lemma weightOff {w i : ℤ} (hi : i ∉ win w) : b w i = 0 := by
  simp [win] at hi
  rw [b,max_eq_left (show w-|i| ≤ 0 by rw [abs_eq_max_neg]; omega),Int.cast_zero]

lemma weightIn {w i : ℤ} (hi : i ∈ win w) : b w i = ((w-|i|:ℤ):ℝ) := by
  simp [win] at hi
  rw [b, max_eq_right (by rw [abs_eq_max_neg]; omega)]

lemma weightAt (w j : ℤ) :
    ∑ i ∈ win w, b w i * (if i=j then 1 else 0) = b w j := by
  by_cases h : j ∈ win w
  · simp [mul_ite,h]
  · simp [mul_ite,h,weightOff h]

lemma laplace {w i : ℤ} (hi : i ∈ win w) :
    2*b w i - b w (i+1) - b w (i-1) = if i=0 then 2 else 0 := by
  simp [win] at hi
  unfold b
  have e : 2*max 0 (w-|i|)-max 0 (w-|i+1|)-max 0 (w-|i-1|)=(if i=0 then (2:ℤ) else 0) := by
    simp only [abs_eq_max_neg];split <;> omega
  split_ifs at e ⊢ <;> exact_mod_cast e

lemma stencil (δ : ℝ) (i j : ℤ) :
    corr δ (i-j) = (if j=i then 1 else 0) -
       ((if j=i+1 then (1:ℝ) else 0)+(if j=i-1 then 1 else 0))*((1-δ)/2) := by
  unfold corr
  rw [abs_eq_max_neg]
  split_ifs <;> first | omega | ring1

theorem row {w i : ℤ} (δ : ℝ) (hi : i ∈ win w) :
    ∑ j ∈ win w, b w j * corr δ (i-j) =
      δ*b w i + (if i=0 then 1 else 0)*(1-δ) := by
  simp_rw [stencil,mul_sub,←mul_assoc,mul_add,sum_sub_distrib,←sum_mul,sum_add_distrib,weightAt]
  have e := laplace hi
  split_ifs at e ⊢ <;> linarith [congrArg (fun z : ℝ => z * δ) e]

theorem energy {w : ℤ} (hw : 1 ≤ w) (δ : ℝ) :
    covariance w 0 δ = (1-δ)*w + δ*B w := by
  unfold covariance
  simp only [sub_zero]
  rw [sum_congr rfl (g:=fun i => δ*b w i ^ 2 + b w i * (if i=0 then 1 else 0)*(1-δ))
    (by intro i hi; rw [row δ hi]; ring)]
  rw [sum_add_distrib,←mul_sum,←sum_mul,weightAt,atZero hw]
  unfold B
  ring

theorem disjoint {w h : ℤ} (hh : 2*w ≤ h) (δ : ℝ) :
    covariance w h δ = 0 := by
  apply sum_eq_zero
  intro i hi
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro j hj
  simp only [win, Rectangle.mem_seg] at hi hj
  rw [off_zero δ _ (by omega),mul_zero]

lemma triSum {w : ℤ} (hw : 1 ≤ w) :
    (∑ i ∈ Rectangle.seg 1 w, (i:ℝ)^2) = w*(w+1:ℝ)*(2*w+1)/6 := by
  let P := fun n : ℕ => (n:ℝ)*(n+1:ℝ)*(2*n+1)/6
  rw [Rectangle.seg, sum_image (by intro a _ c _ e; omega)]
  have eq (i : ℕ) : ((↑(1 + (i:ℤ)):ℝ))^2 = P (i+1) - P i := by
    unfold P
    push_cast
    ring
  simp_rw [eq]
  rw [sum_range_sub]
  unfold P
  rw [show w+1-1 = w by omega,show (w.toNat:ℝ)=(w:ℝ) by exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ w by omega))]
  push_cast
  ring

theorem B_exact {w : ℤ} (hw : 1 ≤ w) :
    3*B w = (2*(w:ℝ)^2+1)*w := by
  let L := Rectangle.seg (1-w) 0
  let R := Rectangle.seg 1 (w-1)
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro i h1 h2
    simp only [L,R,Rectangle.mem_seg] at h1 h2
    omega
  have union : win w = L ∪ R := by
    ext i
    simp only [L,R,win,Rectangle.mem_seg,mem_union]
    omega
  have sl : ∑ i ∈ L, b w i ^ 2 = ∑ i ∈ Rectangle.seg 1 w, (i:ℝ)^2 := by
    refine sum_bij' (fun i _ => w+i) (fun i _ => i-w) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [L,Rectangle.mem_seg] at hi ⊢
    all_goals try omega
    rw [weightIn (by simp [win]; omega),abs_of_nonpos hi.2, sub_neg_eq_add]
  have sr : ∑ i ∈ R, b w i ^ 2 = ∑ i ∈ Rectangle.seg 1 (w-1), (i:ℝ)^2 := by
    refine sum_bij' (fun i _ => w-i) (fun i _ => w-i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [R,Rectangle.mem_seg] at hi ⊢
    all_goals try omega
    rw [weightIn (by simp [win]; omega),abs_of_nonneg (by omega)]
  have final : Rectangle.seg 1 w = insert w (Rectangle.seg 1 (w-1)) := by
    ext i; simp; omega
  have z := triSum hw
  rw [final, sum_insert (by simp)] at z
  rw [B,union,sum_union dis,sl,sr,triSum hw]
  linarith


def offsets (w : ℤ) := win (2*w-1)
def sides (w : ℤ) := (offsets w).erase 0

def ac (w s : ℤ) :=
  ∑ i ∈ win w, ∑ j ∈ win w, if j-i=s then b w i * b w j else 0
def coeff (w s : ℤ) := ac w s / B w

lemma posB {w : ℤ} (hw : 1 ≤ w) : 0 < B w := by
  have a : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  linarith [B_exact hw, show 0 < (2*(w:ℝ)^2+1)*w by positivity]

lemma diag (w : ℤ) : ac w 0 = B w := by
  unfold ac B
  apply sum_congr rfl
  intro i hi
  simp [sub_eq_zero,hi,sq]

lemma ac_le (w s : ℤ) : ac w s ≤ B w := by
  have single (k : ℤ) (e : ℝ) (he : 0 ≤ e) :
      ∑ j ∈ win w, (if j=k then e else 0) ≤ e := by
    by_cases h : k ∈ win w <;> simp [h,he]
  have a : 2*ac w s ≤
     ∑ i ∈ win w, ∑ j ∈ win w, ((if j=i+s then b w i ^ 2 else 0) +
       (if i=j-s then b w j ^ 2 else 0)) := by
    unfold ac
    simp_rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split_ifs <;> first | omega | nlinarith [sq_nonneg (b w i-b w j)]
  simp_rw [sum_add_distrib] at a
  have l : (∑ i ∈ win w, ∑ j ∈ win w, (if j=i+s then b w i ^ 2 else 0)) ≤ B w :=
    sum_le_sum fun i _ => single (i+s) (b w i ^ 2) (sq_nonneg _)
  have r : (∑ i ∈ win w, ∑ j ∈ win w, (if i=j-s then b w j ^ 2 else 0)) ≤ B w := by
    rw [sum_comm]
    exact sum_le_sum fun j _ => single (j-s) (b w j ^ 2) (sq_nonneg _)
  linarith

theorem coeff_unit {w : ℤ} (hw : 1 ≤ w) (s : ℤ) :
    0 ≤ coeff w s ∧ coeff w s ≤ 1 := by
  have hb (i : ℤ) : 0 ≤ b w i := by unfold b; positivity
  have p : 0 ≤ ac w s := by
    unfold ac
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hb i) (hb j)
    · exact le_rfl
  exact ⟨div_nonneg p (posB hw).le,(div_le_one (posB hw)).mpr (ac_le _ _)⟩

/-- Corrected expectation, as an identity for every covariance sequence. -/
theorem unbiased {w : ℤ} (hw : 1 ≤ w) (h : ℤ) (r : ℤ → ℝ) :
    (∑ i ∈ win w, ∑ j ∈ win w, b w i*b w j*r (h+(j-i))) / B w -
      (∑ s ∈ sides w, coeff w s*r (h+s)) = r h := by
  have step : (∑ s ∈ offsets w, ac w s*r (h+s)) =
      ∑ i ∈ win w, ∑ j ∈ win w, b w i*b w j*r (h+(j-i)) := by
    unfold ac
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have mem : j-i ∈ offsets w := by
      simp only [offsets,win,Rectangle.mem_seg] at hi hj ⊢; omega
    simp [ite_mul,mem]
  have m : 0 ∈ offsets w := by simp [offsets,win];omega
  rw [← step,div_eq_mul_inv,sum_mul]
  simp_rw [show ∀ s : ℤ, ac w s * r (h+s) * (B w)⁻¹ = coeff w s*r (h+s) by
    intro s;unfold coeff;ring]
  rw [←add_sum_erase _ _ m, show coeff w 0 = 1 by rw [coeff,diag,div_self (posB hw).ne'],one_mul,add_zero]
  unfold sides
  ring


open Lower

def raw (w x : ℤ) (h : ℕ) (p : Site) :=
  b w (p.1-x)*b w (p.2-(x+h))

def prod (w x : ℤ) (h : ℕ) (p : Site) := raw w x h p / B w

def fixup (S : Finset ℤ) (w : ℤ) (h : ℕ) (p : Site) :=
  if (Lower.lag p:ℤ) - h ∈ sides w then
    coeff w ((Lower.lag p:ℤ)-h) / ((bin S (Lower.lag p)).card:ℝ) else 0

variable {w x : ℤ} {h : ℕ} {S : Finset ℤ}

lemma raw_sum (hh : 2*w ≤ (h:ℤ)) (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S)
    (f : Site → ℝ) :
    ∑ p ∈ pairs S, raw w x h p * f p =
    ∑ i ∈ win w, ∑ j ∈ win w, b w i * b w j * f (x+i,x+h+j) := by
  let g := fun p : Site => (x+p.1,x+h+p.2)
  have sub : ((win w ×ˢ win w).image g) ⊆ pairs S := by
    intro p hp
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(fit i hi).1,(fit j hj).2⟩,?_⟩
    simp only [win,Rectangle.mem_seg,g] at hi hj ⊢
    omega
  rw [←sum_subset sub (by
    intro p _ hp
    unfold raw
    by_cases a : p.1-x ∈ win w
    · have z : p.2-(x+h) ∉ win w := by
        intro q
        apply hp
        exact mem_image.mpr ⟨(p.1-x,p.2-(x+h)),mem_product.mpr ⟨a,q⟩,by simp [g]⟩
      rw [weightOff z,mul_zero,zero_mul]
    · rw [weightOff a,zero_mul,zero_mul])]
  rw [sum_image (by
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ e
    simpa [g] using e), sum_product]
  simp [g,raw]

lemma mean_prod (hh : 2*w ≤ (h:ℤ)) (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S)
    (t : ℕ) : mean S (prod w x h) t = coeff w ((t:ℤ)-h) := by
  have e : mean S (prod w x h) t =
      (∑ p ∈ pairs S, raw w x h p * indicator t p) / B w := by
    simp only [mean,bin,sum_filter,prod,indicator,mul_ite,mul_one,mul_zero,div_eq_mul_inv,
      sum_mul,ite_mul,zero_mul]
  rw [e,raw_sum hh fit,coeff,ac]
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [indicator,Lower.lag,mul_ite,mul_one,mul_zero]
  simp only [win,Rectangle.mem_seg] at hi hj
  split_ifs <;> first | rfl | omega

lemma side_pos {s : ℤ} (hh : 2*w ≤ (h:ℤ)) (hs : s ∈ sides w) : 0 < (h:ℤ)+s := by
  simp only [sides,mem_erase,offsets,win,Rectangle.mem_seg] at hs
  omega

lemma ac_off {s : ℤ} (hs : s ∉ offsets w) : ac w s = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  simp only [win,offsets,Rectangle.mem_seg] at hi hj hs
  exact if_neg (by omega)

variable {C n : ℝ}

lemma many (pos : 0 < n) (hc : 0 < C)
    (mult : ∀ s ∈ sides w, n ≤ C*((bin S ((h:ℤ)+s).toNat).card:ℝ))
    (t : ℕ) (ht : (t:ℤ)-h ∈ sides w) :
    n ≤ C*((bin S t).card:ℝ) ∧ 0 < ((bin S t).card:ℝ) := by
  have a := mult _ ht
  rw [show ((h:ℤ)+((t:ℤ)-h)).toNat = t by omega] at a
  exact ⟨a,pos_of_mul_pos_right (pos.trans_le a) hc.le⟩

theorem valid (hw : 1 ≤ w) (hh : 2*w ≤ (h:ℤ))
    (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S)
    (pos : 0 < n) (hc : 0 < C)
    (mult : ∀ s ∈ sides w, n ≤ C*((bin S ((h:ℤ)+s).toNat).card:ℝ)) :
    feasible S h (fun p => prod w x h p - fixup S w h p) := by
  intro t
  rw [mean,sum_sub_distrib]
  change mean S (prod w x h) t - _ = _
  rw [mean_prod hh fit]
  rw [sum_congr rfl (g:=fun _ => if (t:ℤ)-h ∈ sides w then
        coeff w ((t:ℤ)-h) / ((bin S t).card:ℝ) else 0)
      (by intro p hp; unfold fixup; rw [(mem_filter.mp hp).2])]
  rw [sum_const,nsmul_eq_mul]
  by_cases z : t=h
  · subst t
    simp [sides,coeff,diag,(posB hw).ne']
  rw [if_neg z]
  by_cases a : (t:ℤ)-h ∈ sides w
  · rw [if_pos a, mul_div_cancel₀ _ (many pos hc mult t a).2.ne',sub_self]
  have b : (t:ℤ)-h ∉ offsets w := fun g => a (mem_erase.mpr ⟨by omega,g⟩)
  rw [if_neg a,coeff,ac_off b,zero_div,mul_zero,sub_zero]


lemma raw_cross (hh : 2*w ≤ (h:ℤ)) (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S)
    (δ : ℝ) :
    risk S δ (raw w x h) = covariance w 0 δ ^ 2 := by
  have inner (p : Site) :
      (∑ q ∈ pairs S, raw w x h p * raw w x h q * cov δ p q) =
      raw w x h p * ∑ k ∈ win w, ∑ l ∈ win w, b w k*b w l*cov δ p (x+k,x+h+l) := by
    simp_rw [mul_assoc]
    rw [←mul_sum, raw_sum hh fit (fun q => cov δ p q)]
    simp_rw [mul_assoc]
  unfold risk cross
  simp_rw [inner]
  rw [raw_sum hh fit (fun p => ∑ k ∈ win w, ∑ l ∈ win w, b w k*b w l*cov δ p (x+k,x+h+l))]
  conv_lhs =>
    arg 2; ext i; simp only [mul_sum]; rw [sum_comm]
  unfold covariance
  rw [sq]
  simp only [sub_zero,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro l hl
  simp only [win,Rectangle.mem_seg] at hi hj hk hl
  simp only [cov,←corr_eq_cov]
  rw [off_zero δ (x+i-(x+h+l)) (by omega),
      show x+i-(x+k) = i-k by omega,show x+h+j-(x+h+l)=j-l by omega]
  ring

theorem product_risk (hw : 1 ≤ w) (hh : 2*w ≤ (h:ℤ))
    (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S) (δ : ℝ) :
    risk S δ (prod w x h) = (((1-δ)*w + δ*B w)/B w)^2 := by
  rw [←energy hw,div_pow,←raw_cross hh fit]
  unfold risk cross prod
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [←inv_pow]
  ring

lemma rescale (hw : 1 ≤ w) {M : ℤ} (lo : M ≤ 8*w) (hi : 4*w ≤ M)
    {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) (hd : δ*(M:ℝ)^2 ≤ 1) :
    (((1-δ)*w + δ*B w)/B w)^2 ≤ 129^2/(M:ℝ)^4 := by
  have wp : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have m8 : (M:ℝ) ≤ 8*w := by exact_mod_cast lo
  have bb := posB hw
  have n1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ mp.le m8 2) wp.le
  have n2 := mul_le_mul_of_nonneg_right hd bb.le
  have n3 : ((1-δ)*w + δ*B w)/B w ≤ 129/(M:ℝ)^2 := by
    rw [div_le_div_iff₀ bb (by positivity)]
    linarith [B_exact hw,show 0 ≤ δ*(w:ℝ)*M^2 by positivity]
  rw [show (M:ℝ)^4 = ((M:ℝ)^2)^2 by ring,←div_pow]
  exact pow_le_pow_left₀ (div_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) wp.le) (mul_nonneg hn bb.le)) bb.le) n3 2


lemma side_card {M : ℤ} (hw : 1 ≤ w) (hi : 4*w ≤ M) :
    ((sides w).card:ℝ) ≤ M := by
  have z : ((sides w).card:ℤ) ≤ M := by
    have a : (sides w).card ≤ (offsets w).card := card_le_card (erase_subset _ _)
    rw [offsets,win,Rectangle.card_seg] at a
    omega
  exact_mod_cast z

lemma fix_square (S : Finset ℤ) (hh : 2*w ≤ (h:ℤ)) (p : Site) :
    (fixup S w h p)^2 =
      ∑ s ∈ sides w, if Lower.lag p=((h:ℤ)+s).toNat then
        (coeff w s / ((bin S ((h:ℤ)+s).toNat).card:ℝ))^2 else 0 := by
  have e : (∑ s ∈ sides w, if Lower.lag p=((h:ℤ)+s).toNat then
        (coeff w s / ((bin S ((h:ℤ)+s).toNat).card:ℝ))^2 else 0) =
      ∑ s ∈ sides w, if s=(Lower.lag p:ℤ)-h then
        (coeff w s / ((bin S (Lower.lag p)).card:ℝ))^2 else 0 := by
    apply sum_congr rfl
    intro i hi
    have t := side_pos hh hi
    split_ifs with a b
    · rw [←a]
    · omega
    · omega
    · rfl
  rw [e]
  by_cases a : (Lower.lag p:ℤ)-h ∈ sides w <;> simp [fixup,a]

theorem fix_squares {M : ℤ} (hw : 1 ≤ w) (hi : 4*w ≤ M) (hh : 2*w ≤ (h:ℤ))
    (pos : 0 < n) (hc : 0 < C)
    (mult : ∀ s ∈ sides w, n ≤ C*((bin S ((h:ℤ)+s).toNat).card:ℝ)) :
    (∑ p ∈ pairs S, (fixup S w h p)^2) ≤ C*M/n := by
  simp_rw [fix_square S hh]
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ sides w, C/n := by
      apply sum_le_sum
      intro s hs
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      let m := ((bin S ((h:ℤ)+s).toNat).card:ℝ)
      change m * (coeff w s / m)^2 ≤ C/n
      have bound : n ≤ C*m := mult s hs
      have mp := pos_of_mul_pos_right (pos.trans_le bound) hc.le
      have z : m * (coeff w s / m)^2 = (coeff w s)^2/m := by field_simp; ring
      rw [z,div_le_div_iff₀ mp pos]
      have a := coeff_unit hw s
      calc
        _ ≤ 1^2*n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.1 a.2 2) pos.le
        _ ≤ C*m := by simpa using bound
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm _ C]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (side_card hw hi) hc.le) pos.le

/-- From the actual unordered-product Gaussian risk and observed windows,
    no assumption on independence of the correction is needed. -/
theorem rare_bound {δ v : ℝ} {M : ℤ}
    (opt : Optimal S δ h v) (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hw : 1 ≤ w) (lo : M ≤ 8*w) (hi : 4*w ≤ M) (hh : M < (h:ℤ))
    (hd : δ*(M:ℝ)^2 ≤ 1) (pos : 0 < n) (hc : 0 < C)
    (fit : ∀ i ∈ win w, x+i ∈ S ∧ x+(h:ℤ)+i ∈ S)
    (mult : ∀ s ∈ sides w, n ≤ C*((bin S ((h:ℤ)+s).toNat).card:ℝ)) :
    v ≤ 2*129^2/(M:ℝ)^4 + 16*C*(M:ℝ)/n := by
  have len : 2*w ≤ (h:ℤ) := by omega
  have t := opt.2 _ (valid hw len fit pos hc mult)
  apply (t.trans (risk_diff S hn hu _ _)).trans
  rw [product_risk hw len fit]
  have a := rescale hw lo hi hn hu hd
  have b := (risk_upper S hn hu (fixup S w h)).trans
    (mul_le_mul_of_nonneg_left (fix_squares hw hi len pos hc mult) (by norm_num : (0:ℝ) ≤ 8))
  apply (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

#print axioms B_exact
#print axioms energy
#print axioms disjoint
#print axioms coeff_unit
#print axioms unbiased
#print axioms valid
#print axioms product_risk
#print axioms fix_squares
#print axioms rare_bound

end Filters
