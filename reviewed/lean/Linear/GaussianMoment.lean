import GaussianStein
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

def Bound (c : Bool) (w : I → ℝ) (m : ℕ) (L : ℝ) :=
  (∃ a : ℝ, Moment (fun x => score c w x ^ m) a ∧ |a| ≤ L^m) ∧
  ∀ i : I, ∃ u : ℝ, Moment (fun x => aux c (x i) * score c w x ^ m) u ∧ |u| ≤ 2*L^m

lemma scale_bound {a b : ℝ} {m : ℕ} (c : Bool) :
    |fac c*m*a*b| ≤ 2*m*|a| *|b| := by
  simp only [abs_mul, Nat.abs_cast]
  have h : |fac c| ≤ 2 := by cases c <;> norm_num [fac]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (abs_nonneg _)) (abs_nonneg _)

theorem bound (c : Bool) (w : I → ℝ) (m : ℕ) {L : ℝ} (hp : 0 < L)
    (hw : ∀ i, 4*m*|w i| ≤ L)
    (hs : 4*m*(∑ i, w i^2) ≤ L^2) : Bound c w m L := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      refine ⟨⟨1,?_,by norm_num⟩,fun i => ⟨1,?_,by norm_num⟩⟩
      · simpa using (mconst (I:=I) 1)
      · simpa using identity_moment i c
    | succ m =>
      have earlier (k : ℕ) (hk : k ≤ m) : Bound c w k L := by
        have le : (k:ℝ) ≤ ↑(m+1) := by exact_mod_cast (show k ≤ m+1 by omega)
        refine ih k (by omega) (fun i => le_trans ?_ (hw i)) (le_trans ?_ hs)
        · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
      obtain ⟨_,hu⟩ := earlier m le_rfl
      choose u Um Ub using hu
      choose v Vm Vb using (earlier (m-1) (by omega)).2
      let t := fun i => fac c*m*w i*v i
      have ht (i : I) : Moment (fun x => noise c (x i) * score c w x ^ m) (t i) :=
        ((Vm i).smul _).replace (score_ibp i c w m)
      have bt (i : I) : |t i| ≤ 4*m*|w i| *L^(m-1) := by
        refine (scale_bound c).trans ?_
        linarith only [mul_le_mul_of_nonneg_left (Vb i)
          (show 0 ≤ 2*(m:ℝ)*|w i| by positivity)]
      let E := ∑ i, w i*t i
      have Em : Moment (fun x => score c w x ^ (m+1)) E := by
        have hh := msum univ (fun i x => w i*(noise c (x i)*score c w x^m))
          (fun i => w i*t i) (fun i _ => (ht i).smul (w i))
        convert hh using 1
        funext x
        simp only [←mul_assoc,←sum_mul,pow_succ']
        rfl
      have Eb : |E| ≤ L^(m+1) := by
        unfold E
        refine (abs_sum_le_sum_abs _ _).trans ?_
        cases m with
        | zero => simp [t]; positivity
        | succ k =>
          have r : 4*((k+1:ℕ):ℝ)*(∑ i, w i^2) ≤ L^2 := by
            refine le_trans ?_ hs
            exact mul_le_mul_of_nonneg_right (by simp) (sum_nonneg fun _ _ => sq_nonneg _)
          refine le_trans ?_ ?_ (b:=4*((k+1:ℕ):ℝ)*(∑ i, w i^2)*L^k)
          · rw [mul_sum,sum_mul]
            refine sum_le_sum fun i _ => ?_
            rw [abs_mul]
            refine (mul_le_mul_of_nonneg_left (bt i) (abs_nonneg _)).trans ?_
            simp only [Nat.add_sub_cancel]
            apply le_of_eq
            rw [← sq_abs (w i)]
            ring
          · rw [show k+1+1=k+2 by omega,pow_add,mul_comm (L^k)]
            exact mul_le_mul_of_nonneg_right r (by positivity)
      refine ⟨⟨E,Em,Eb⟩,fun i => ?_⟩
      cases c with
      | false => exact ⟨E,by simpa [aux] using Em,by linarith [abs_nonneg E]⟩
      | true =>
        refine ⟨E+fac true*(m+1:ℕ)*w i*u i,?_,?_⟩
        · have h := ((Um i).smul (fac true*(m+1:ℕ)*w i)).replace
            (by simpa only [Nat.add_sub_cancel] using score_ibp i true w (m+1))
          convert Em.add h using 1; funext x; simp [noise,aux]; ring
        · refine (abs_add_le ..).trans ?_
          have p := (scale_bound (m:=m+1) (a:=w i) (b:=u i) true).trans
            (mul_le_mul_of_nonneg_left (Ub i) (by positivity))
          rw [pow_succ] at Eb ⊢
          linarith only [Eb,p,mul_le_mul_of_nonneg_right (hw i) (show 0 ≤ L^m by positivity)]

#print axioms bound
end LinearCode.Gauss
