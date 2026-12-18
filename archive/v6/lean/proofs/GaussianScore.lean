import LowerModel

open Finset Joint.Runs
noncomputable section
namespace Lower.Gaussian

def Inv (S : Finset ℤ) (δ : ℝ) (K : ℤ → ℤ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∑ i ∈ S, maCov δ x i * K i y) = if x=y then 1 else 0

def M (j : ℕ) (x y : ℤ) : ℝ := if |y-x| = (j:ℤ) then 1 else 0

def full (S : Finset ℤ) (K : ℤ → ℤ → ℝ) (j : ℕ) (u v : ℤ) :=
  ∑ i ∈ S, K u i * ∑ t ∈ S, M j i t * K v t

def score (S : Finset ℤ) (K : ℤ → ℤ → ℝ) (j : ℕ) (p : Site) : ℝ :=
  (full S K j p.1 p.2 + if p.1 < p.2 then full S K j p.2 p.1 else 0) / 2

/-- The four indices are ordered around the trace of M_i K M_j K. -/
def trace (S : Finset ℤ) (K : ℤ → ℤ → ℝ) (i j : ℕ) :=
  (∑ x ∈ S, ∑ y ∈ S, ∑ u ∈ S, ∑ v ∈ S,
    M i y x * K x u * M j u v * K v y) / 2

variable {S : Finset ℤ} {δ : ℝ} {K : ℤ → ℤ → ℝ}

lemma ma_sym (δ : ℝ) (i j : ℤ) : maCov δ i j = maCov δ j i := by
  unfold maCov
  rw [abs_sub_comm]
  split_ifs <;> first | rfl | omega

lemma msym (j : ℕ) (x y : ℤ) : M j x y = M j y x := by
  unfold M
  rw [abs_sub_comm]

lemma ind (j : ℕ) {x y : ℤ} (h : x ≤ y) : M j x y = indicator j (x,y) := by
  simp only [M,indicator,lag,abs_of_nonneg (sub_nonneg.mpr h)]
  split_ifs <;> first | rfl | omega

theorem symmetric (inv : Inv S δ K) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    K x y = K y x := by
  have eq (a : ℤ) (ha : a ∈ S) (b : ℤ) :
      K a b = ∑ u ∈ S, ∑ v ∈ S, K u b * (maCov δ u v * K v a) := by
    simp_rw [←mul_sum]
    rw [sum_congr rfl (g:=fun u => K u b * (if u=a then 1 else 0))
      (by intro u hu;rw [inv u hu a ha])]
    simp [mul_ite,ha]
  rw [eq x hx y,eq y hy x,sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [ma_sym]
  ring

lemma folding (S : Finset ℤ) (K : ℤ → ℤ → ℝ) (j : ℕ) (f : Site → ℝ)
    (sym : ∀ x y, f (x,y) = f (y,x)) :
    (∑ p ∈ pairs S, f p * score S K j p) =
    (∑ x ∈ S, ∑ y ∈ S, f (x,y) * full S K j x y) / 2 := by
  let L := fun x y : ℤ => if x≤y then f (x,y)*full S K j x y else 0
  let R := fun x y : ℤ => if x<y then f (x,y)*full S K j y x else 0
  rw [pairs,sum_filter,sum_product]
  have e (x y : ℤ) :
      (if x≤y then f (x,y)*score S K j (x,y) else 0) = (L x y + R x y) * (2:ℝ)⁻¹ := by
    unfold L R score
    simp only
    split_ifs <;> first | omega | ring1
  simp only [e,←sum_mul,sum_add_distrib,div_eq_mul_inv]
  rw [sum_comm (f:=R),←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold L R
  rw [sym y x]
  split_ifs <;> first | omega | ring1

lemma contract (inv : Inv S δ K) {x : ℤ} (hx : x ∈ S) (f : ℤ → ℝ) :
    (∑ u ∈ S, maCov δ x u * ∑ v ∈ S, K u v * f v) = f x := by
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [←sum_mul]
  rw [sum_congr rfl (g:=fun v => (if x=v then 1 else 0)*f v)
    (by intro v hv;rw [inv x hx v hv])]
  simp [ite_mul,hx]

lemma collapse (inv : Inv S δ K) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    (∑ u ∈ S, ∑ v ∈ S, maCov δ x u * maCov δ y v * full S K j u v) = M j x y := by
  rw [sum_comm]
  have step (v : ℤ) :
      (∑ u ∈ S, maCov δ x u * maCov δ y v * full S K j u v) =
      maCov δ y v * ∑ t ∈ S, K v t * M j x t := by
    have e := contract inv hx (fun i => ∑ t ∈ S, M j i t * K v t)
    simp_rw [mul_comm (K v _) (M j x _)]
    rw [← e,mul_sum]
    apply sum_congr rfl
    intro u _
    unfold full
    ring
  simp_rw [step]
  exact contract inv hy (M j x)


/-- The score solves the product covariance system even when j=0. -/
theorem score_eq (inv : Inv S δ K) (j : ℕ) (p : Site) (hp : p ∈ pairs S) :
    (∑ q ∈ pairs S, cov δ p q * score S K j q) = indicator j p := by
  rcases p with ⟨x,y⟩
  obtain ⟨a,b⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp a
  have flip (u v : ℤ) : cov δ (x,y) (u,v) = cov δ (x,y) (v,u) := by
    unfold cov
    ring
  rw [folding S K j _ flip,← ind j b]
  have e (u v : ℤ) : cov δ (x,y) (u,v) * full S K j u v =
      maCov δ x u * maCov δ y v * full S K j u v +
      maCov δ y u * maCov δ x v * full S K j u v := by
    unfold cov
    ring
  simp only [e,sum_add_distrib]
  rw [collapse inv hx hy,collapse inv hy hx,msym j y x]
  ring

theorem trace_eq (inv : Inv S δ K) (i j : ℕ) :
    mean S (score S K j) i = trace S K i j := by
  have e : mean S (score S K j) i =
      ∑ p ∈ pairs S, M i p.1 p.2 * score S K j p := by
    rw [mean,bin,sum_filter]
    apply sum_congr rfl
    intro p hp
    rw [ind i (mem_filter.mp hp).2]
    simp [indicator,ite_mul]
  rw [e, folding S K j (fun p => M i p.1 p.2) (msym i)]
  unfold trace
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y hy
  simp only [full,mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v hv
  rw [msym i x y,symmetric inv hy hv]
  ring

#print axioms symmetric
#print axioms folding
#print axioms score_eq
#print axioms trace_eq
end Lower.Gaussian
