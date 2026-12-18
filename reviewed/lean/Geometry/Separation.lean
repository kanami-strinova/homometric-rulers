import Bounds
open Finset
noncomputable section
namespace ThreeLag
variable {D h : ℕ} {A B : Finset ℕ}

lemma three_site (hl : D ≤ 2*h) (hh : h < D) (hb : Normal B D)
    (has : h ∈ B ∨ D-h ∈ B) :
    ∃ x, OnRuler B x ∧ energy D x = 3 ∧ x 0 = 1 ∧ x D = 1 ∧ 1 ≤ lagSum D h x := by
  obtain ⟨t,ht,hb'⟩ : ∃ t ∈ B, t = h ∨ t = D-h := by
    rcases has with m|m
    · exact ⟨h,m,Or.inl rfl⟩
    · exact ⟨D-h,m,Or.inr rfl⟩
  let T : Finset ℕ := {0,D,t}
  let x : ℕ → ℝ := fun i => if i ∈ T then 1 else 0
  have x0 : x 0 = 1 := by simp [x,T]
  have xd : x D = 1 := by simp [x,T]
  have xt : x t = 1 := by simp [x,T]
  refine ⟨x,?_,?_,x0,xd,?_⟩
  · intro i hi
    apply if_neg
    simp only [T,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact hi hb.1
    · exact hi hb.2.1
    · exact hi ht
  · unfold energy
    have sub : T ⊆ range (D+1) := by
      intro i hi
      simp only [T,mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    rw [← sum_subset sub (fun i _ hi => by simp [x,hi])]
    unfold T
    rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton,x0,xd,xt]
    norm_num
  · have pos : ∀ i, 0 ≤ x i := by intro i; unfold x; split <;> norm_num
    have m : 0 ≤ midSum D h x :=
      sum_nonneg fun i _ => mul_nonneg (pos i) (pos (i+h))
    rw [split_lag hh, x0,xd,one_mul,mul_one]
    rcases hb' with e|e <;> rw [e] at xt
    · linarith [pos (D-h)]
    · linarith [pos h]

lemma four_site (hl : D ≤ 2*h) (hh : h < D) (ht : D-h ≠ h) (hb : Normal B D)
    (has : h ∈ B ∧ D-h ∈ B) (v : ℝ) (hv : 0 ≤ v) :
    ∃ x, OnRuler B x ∧ energy D x = 2 + 2*v^2 ∧ x 0 = 1 ∧ x D = 1 ∧
      2*v ≤ lagSum D h x := by
  let T : Finset ℕ := {0,D,h,D-h}
  let x : ℕ → ℝ := fun i =>
    if i ∈ T then (if i = 0 ∨ i = D then 1 else v) else 0
  have x0 : x 0 = 1 := by simp [x,T]
  have xd : x D = 1 := by simp [x,T]
  have xh : x h = v := by simp [x,T,show h ≠ 0 by omega,show h ≠ D by omega]
  have xk : x (D-h) = v := by simp [x,T,show D-h ≠ 0 by omega,show D-h ≠ D by omega]
  refine ⟨x,?_,?_,x0,xd,?_⟩
  · intro i hi
    apply if_neg
    simp only [T,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact hi hb.1
    · exact hi hb.2.1
    · exact hi has.1
    · exact hi has.2
  · unfold energy
    have sub : T ⊆ range (D+1) := by
      intro i hi
      simp only [T,mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    rw [← sum_subset sub (fun i _ hi => by simp [x,hi])]
    unfold T
    rw [sum_insert (by simp; omega),sum_insert (by simp; omega),
      sum_insert (by simp; omega),sum_singleton,x0,xd,xh,xk]
    ring
  · have pos : ∀ i, 0 ≤ x i := by
      intro i
      unfold x
      split_ifs <;> first | exact hv | norm_num
    have m : 0 ≤ midSum D h x :=
      sum_nonneg fun i _ => mul_nonneg (pos i) (pos (i+h))
    rw [split_lag hh, x0,xd,xk,xh]
    linarith

def Separates (A B : Finset ℕ) (D : ℕ) (g : ℝ) : Prop :=
  ∃ (h : ℕ) (a b : ℝ), D ≤ 2*h ∧ h < D ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
    (∀ x, OnRuler A x → g * energy D x ≤ form D h a b x) ∧
    (∃ y, OnRuler B y ∧ 0 < energy D y ∧ form D h a b y ≤ -g * energy D y)

lemma attachment_cases (lt : ends A D h < ends B D h) :
    (h ∉ A ∧ D-h ∉ A ∧ (h ∈ B ∨ D-h ∈ B)) ∨
    (D-h ≠ h ∧ (h ∉ A ∨ D-h ∉ A) ∧ h ∈ B ∧ D-h ∈ B) := by
  unfold ends mark at lt
  split_ifs at lt <;> first | omega | simp_all
  all_goals intro eq; simp_all

theorem separate (ha : Normal A D) (hb : Normal B D)
    (hm : Homo A B D) (hc : ¬Congruent A B D) :
    Separates A B D (1/32) := by
  obtain ⟨h,hl,hh,lt⟩ := long_lag ha hb hm hc
  rcases attachment_cases lt with ⟨na,na',has⟩|⟨ht,na,has⟩
  · refine ⟨h,4/5,4/5,hl,hh,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · intro x hx
      linarith [zero_bound hl hh na na' x hx]
    obtain ⟨y,hy,ey,y0,yd,ys⟩ := three_site hl hh hb has
    refine ⟨y,hy,by rw [ey]; norm_num,?_⟩
    unfold form
    rw [y0,yd,ey]
    linarith
  · refine ⟨h,1/2,3/4,hl,hh,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · intro x hx
      linarith [one_bound hl hh ht na x hx]
    obtain ⟨y,hy,ey,y0,yd,ys⟩ := four_site hl hh ht hb has (3/4) (by norm_num)
    refine ⟨y,hy,by rw [ey]; norm_num,?_⟩
    unfold form
    rw [y0,yd,ey]
    linarith

theorem two_way (ha : Normal A D) (hb : Normal B D)
    (hm : Homo A B D) (hc : ¬Congruent A B D) :
    Separates A B D (1/32) ∧ Separates B A D (1/32) := by
  refine ⟨separate ha hb hm hc, separate hb ha (fun i hi => (hm i hi).symm) ?_⟩
  rintro (e|e)
  · exact hc (.inl fun i hi => (e i hi).symm)
  apply hc
  right
  intro i hi
  have eq := e (D-i) (by omega)
  rw [show D-(D-i)=i by omega] at eq
  exact eq.symm

#print axioms separate
#print axioms two_way
end ThreeLag

