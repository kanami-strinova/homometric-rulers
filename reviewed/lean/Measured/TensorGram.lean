import ColumnPiece
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
open Shape
variable {D E U J K : Type} [Fintype U] [Fintype J] [Fintype K]
  [Fintype D] [Fintype E]

def ortho (V : K → J → ℝ) :=
  ∀ i j, ∑ u, V i u * V j u = if i=j then (1:ℝ) else 0

def synth (V : K → J → ℝ) (c : K → ℝ) : J → ℝ :=
  fun u => ∑ i, V i u*c i

theorem synth_energy {V : K → J → ℝ} (orth : ortho V) (c : K → ℝ) :
    energy (synth V c) = energy c := by
  have e (u : J) : (synth V c u)^2 =
      ∑ i, ∑ j, V i u * V j u * (c i*c j) := by
    rw [synth,sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold energy
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [←sum_mul,orth i,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,sq]

def Gram (X : D → E → ℝ) (x : D → ℝ) :=
  ∀ i j, ∑ e, X i e * X j e = if i=j then x i else 0

omit [Fintype D] in
lemma diag {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x) (i : D) : 0 ≤ x i := by
  have h := hx i i
  rw [if_pos rfl] at h
  exact h ▸ sum_nonneg fun _ _ => mul_self_nonneg _

def power (X : D → E → ℝ) (u : U → D) (v : U → E) := ∏ j, X (u j) (v j)
def wk (x : D → ℝ) (u : U → D) := ∏ j, x (u j)

variable [DecidableEq U]
omit [Fintype D] in
theorem power_gram {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x) :
    Gram (power (U:=U) X) (wk x) := by
  intro u v
  calc
    _ = ∏ i, ∑ e, X (u i) e * X (v i) e := by
      rw [Fintype.prod_sum]
      simp only [power,prod_mul_distrib]
    _ = _ := by
      simp only [hx _ _]
      by_cases h : u = v
      · subst v;simp [wk]
      rw [if_neg h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)

def analysisRow (X : D → E → ℝ) (f : D → ℝ) := fun e => ∑ i, f i * X i e

lemma fibre_energy {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x) (f : D → ℝ) :
    energy (analysisRow X f) = ∑ i, f i ^ 2 * x i := by
  have e (u : E) : (analysisRow X f u)^2 =
      ∑ i, ∑ j, X i u * X j u * (f i*f j) := by
    rw [analysisRow,sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold energy
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [←sum_mul,hx i,ite_mul,zero_mul,Fintype.sum_ite_eq,sq,mul_comm (x i)]

def pureWeight (u v : U → D) := ∃ e : Equiv.Perm U, ∀ i, u i = v (e i)

lemma norm_row {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x)
    (f : (U → D) → ℝ) (v : U → D)
    (one : ∑ i, f i * f i = 1) (p : ∀ u, f u ≠ 0 → pureWeight u v) :
    energy (analysisRow (power X) f) = wk x v := by
  rw [fibre_energy (power_gram hx)]
  calc
    _ = ∑ i, f i * f i * wk x v := by
      apply sum_congr rfl
      intro u _
      by_cases e : f u = 0
      · simp [e]
      obtain ⟨π,fix⟩ := p u e
      have eq : wk x u = wk x v :=
        Fintype.prod_equiv π _ _ (fun i => congrArg x (fix i))
      rw [eq,sq]
    _ = _ := by rw [←sum_mul,one,one_mul]

def imagePower (V : K → (U → D) → ℝ) (X : D → E → ℝ) :
    ((U → D) × (U → E)) → ℝ :=
  fun z => synth V (fun k => analysisRow (power X) (V k) z.2) z.1

theorem projection_trace {X : D → E → ℝ} {x : D → ℝ} (hx : Gram X x)
    {V : K → (U → D) → ℝ} (orth : ortho V)
    (v : K → U → D) (p : ∀ k u, V k u ≠ 0 → pureWeight u (v k)) :
    energy (imagePower V X) = ∑ k, wk x (v k) := by
  unfold energy imagePower
  rw [Fintype.sum_prod_type,sum_comm]
  calc
    _ = ∑ b : U → E, ∑ k, (analysisRow (power X) (V k) b)^2 := by
      exact sum_congr rfl fun b _ => synth_energy orth (fun k => analysisRow (power X) (V k) b)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => norm_row hx (V k) (v k) (by simpa using orth k k) (p k)

#print axioms projection_trace
end PriorCheck.Branch