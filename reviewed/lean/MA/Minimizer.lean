import Positive
import Isolated

/-!
Finite orthogonal projection without an external optimization oracle.
Slice an affine family by a single coefficient. Minimizers in two
different slices determine a line. Its minimum is orthogonal both to
that line and to every difference tangent to the slices. This proves
attainment also at the MA boundary.
-/
open Finset
noncomputable section
namespace Lower
namespace Projection

variable {S : Finset ℤ} {δ : ℝ} {P : Coeff → Prop} {p : Site}

def step (X Y Z : Coeff) (t : ℝ) : Coeff := fun i => X i + t*(Y i-Z i)
def Closed (P : Coeff → Prop) :=
  ∀ X Y Z, P X → P Y → P Z → ∀ t, P (step X Y Z t)
def Stationary (S : Finset ℤ) (δ : ℝ) (P : Coeff → Prop) (M : Coeff) :=
  ∀ X Y, P X → P Y → cross S δ M X = cross S δ M Y

lemma right_step (S : Finset ℤ) (δ : ℝ) (A X Y Z : Coeff) (t : ℝ) :
    cross S δ A (step X Y Z t) =
      cross S δ A X + t*(cross S δ A Y-cross S δ A Z) := by
  unfold cross step
  simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma left_step (S : Finset ℤ) (δ : ℝ) (A X Y Z : Coeff) (t : ℝ) :
    cross S δ (step X Y Z t) A =
      cross S δ X A + t*(cross S δ Y A-cross S δ Z A) := by
  rw [cross_sym,right_step,cross_sym S δ A X,cross_sym S δ A Y,cross_sym S δ A Z]

lemma in_slice {M : Coeff} (h : Closed P) (mp : P M)
    (st : Stationary S δ (fun X => P X ∧ X p=M p) M)
    (X Y : Coeff) (x : P X) (y : P Y) (eq : X p=Y p) :
    cross S δ M X = cross S δ M Y := by
  have e := st (step M X Y 1) M ⟨h _ _ _ mp x y _,by simp [step,eq]⟩ ⟨mp,rfl⟩
  rw [right_step] at e
  linarith

lemma join_two (hn : 0 ≤ δ) (hu : δ ≤ 1) (hp : p ∈ pairs S) (h : Closed P)
    (M N : Coeff) (m : P M) (n : P N) (diff : N p ≠ M p)
    (sm : Stationary S δ (fun X => P X ∧ X p=M p) M)
    (sn : Stationary S δ (fun X => P X ∧ X p=N p) N) :
    ∃ A, P A ∧ Stationary S δ P A := by
  let b := cross S δ M N - cross S δ M M
  let c := cross S δ N N - cross S δ N M
  have pos : 0 < c-b := by
    have r := risk_strict (S:=S) (W:=fun i => N i - 1*M i) hn hu
      ⟨p,hp,by simpa using sub_ne_zero.mpr diff⟩
    rw [risk_expand,cross_sym S δ M N] at r
    unfold b c
    rw [cross_sym S δ M N]
    unfold risk at r
    linarith
  let u := -b/(c-b)
  have choose : b+u*(c-b)=0 := by
    unfold u
    rw [div_mul_cancel₀ _ pos.ne']
    ring
  refine ⟨step M N M u,h _ _ _ m n m _,?_⟩
  intro X Y x y
  let t := (Y p-X p)/(N p-M p)
  have eq : step X N M t p = Y p := by
    unfold step t
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr diff)]
    ring
  have a := in_slice h m sm _ Y (h _ _ _ x n m t) y eq
  have d := in_slice h n sn _ Y (h _ _ _ x n m t) y eq
  rw [right_step] at a d
  change cross S δ M X + t*b = cross S δ M Y at a
  change cross S δ N X + t*c = cross S δ N Y at d
  rw [left_step,left_step,← a,← d]
  linarith only [congrArg (fun z => t*z) choose]

theorem stationary (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (T : Finset Site) (sub : T ⊆ pairs S)
    (P : Coeff → Prop) (h : Closed P) (ne : ∃ A, P A)
    (fixed : ∀ X Y, P X → P Y → ∀ i ∈ pairs S, i ∉ T → X i = Y i) :
    ∃ M, P M ∧ Stationary S δ P M := by
  induction T using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨M,m⟩ := ne
    refine ⟨M,m,?_⟩
    intro X Y x y
    unfold cross
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [fixed X Y x y j hj (by simp)]
  | @insert p T _ ih =>
    have hp := sub (mem_insert_self p T)
    have small : T ⊆ pairs S := Subset.trans (subset_insert _ _) sub
    have slice (A : Coeff) (ha : P A) :
        ∃ M, P M ∧ M p=A p ∧ Stationary S δ (fun X => P X ∧ X p=M p) M := by
      let R := fun X : Coeff => P X ∧ X p=A p
      have hr : Closed R := by
        intro X Y Z x y z t
        exact ⟨h X Y Z x.1 y.1 z.1 t,by simp [step,x.2,y.2,z.2]⟩
      have fr : ∀ X Y, R X → R Y → ∀ i ∈ pairs S, i ∉ T → X i = Y i := by
        intro X Y x y i hi ht
        by_cases eq : i=p
        · rw [eq,x.2,y.2]
        · exact fixed X Y x.1 y.1 i hi (by simp [eq,ht])
      obtain ⟨M,m,st⟩ := ih small R hr ⟨A,ha,rfl⟩ fr
      refine ⟨M,m.1,m.2,?_⟩
      rw [m.2]
      exact st
    obtain ⟨A,a⟩ := ne
    obtain ⟨M,m,_,sm⟩ := slice A a
    by_cases ex : ∃ Y, P Y ∧ Y p ≠ M p
    · obtain ⟨Y,y,d⟩ := ex
      obtain ⟨N,n,e,sn⟩ := slice Y y
      exact join_two hn hu hp h M N m n (by rw [e]; exact d) sm sn
    · have eq (X : Coeff) (x : P X) : X p = M p :=
        Classical.byContradiction (fun d => ex ⟨X,x,d⟩)
      exact ⟨M,m,fun X Y x y => sm X Y ⟨x,eq X x⟩ ⟨y,eq Y y⟩⟩

theorem feasible_closed (S : Finset ℤ) (h : ℕ) : Closed (feasible S h) := by
  intro X Y Z x y z t i
  have e : mean S (step X Y Z t) i =
      mean S X i + t*(mean S Y i-mean S Z i) := by
    simp only [mean,step,sum_add_distrib,← mul_sum,sum_sub_distrib]
  rw [e,x i,y i,z i]
  ring

end Projection

theorem optimal_exists {S : Finset ℤ} {δ : ℝ} {h : ℕ} (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (hm : 0 < (bin S h).card) : ∃ v : ℝ, Optimal S δ h v := by
  obtain ⟨M,m,st⟩ := Projection.stationary S hn hu (pairs S) (fun _ hi => hi)
    (feasible S h) (Projection.feasible_closed S h) ⟨avg S h,avg_mean hm⟩
    (fun _ _ _ _ _ hi no => False.elim (no hi))
  refine ⟨risk S δ M,⟨M,m,rfl⟩,?_⟩
  intro X x
  have e := risk_nonneg S hn hu (fun p => X p - 1*M p)
  rw [risk_expand,st X M x m] at e
  unfold risk at e ⊢
  linarith

#print axioms Projection.join_two
#print axioms Projection.stationary
#print axioms Projection.feasible_closed
#print axioms optimal_exists
end Lower
