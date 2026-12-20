import Iterate
noncomputable section
namespace LinearCode.Gauss
namespace Lift
variable {I : Type} [DecidableEq I] {i : I} {f g : Fn I}
variable {A : (ℝ → ℝ) → ℝ}
def fold (A : (ℝ → ℝ) → ℝ) : List I → Fn I → ℝ
  | [], h => h 0
  | j::l, h => fold A l (step A j h)

lemma fold_const (a : OneMoments A) (l : List I) (v : ℝ) :
    fold A l (fun _ => v) = v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [fold,show step A i (fun _ : I → ℝ => v) = fun _ => v by funext; exact constA a v]
    exact ih

lemma fold_add (a : OneMoments A) (l : List I) (p : Poly f) (q : Poly g) :
    fold A l (fun x => f x + g x) = fold A l f + fold A l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [fold,step_add a i p q,fold,fold]
    exact ih (step_poly a i p) (step_poly a i q)

lemma fold_scale (a : OneMoments A) (l : List I) (v : ℝ) (p : Poly f) :
    fold A l (fun x => v*f x) = v*fold A l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [fold,step_scale a i _ p,fold]
    exact ih (step_poly a i p)

lemma fold_ind (a : OneMoments A) (l : List I) (hi : i ∈ l) (k : ℕ) (p : Free i f) :
    fold A l (fun x => f x*x i^k) = fold A l f * scalar k := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    rw [fold,fold]
    by_cases e : i = j
    · subst j
      have independent : step A i f = f := by
        funext x
        simp only [step,free_update p,constA a]
      rw [step_monomial a p,independent]
      simpa only [mul_comm (scalar k)] using fold_scale a l (scalar k) p.1
    rw [step_other a p.1 e]
    exact ih ((List.mem_cons.mp hi).resolve_left e) (step_free a p j)

lemma fold_mono (a : OneMoments A) (l : List I)
    (nn : ∀ x, 0 ≤ f x) (pg : Poly g) (le : ∀ x, f x ≤ g x) :
    fold A l f ≤ fold A l g := by
  induction l generalizing f g with
  | nil => exact le 0
  | cons j l ih =>
    rw [fold,fold]
    exact ih (fun _ => a.nn (fun _ => nn _)) (step_poly a j pg)
      (fun x => a.mono (fun _ => nn _) (sectionUni j pg x) (fun _ => le _))

theorem lift_moments (a : OneMoments A) (l : List I) (all : ∀ i, i ∈ l) :
    ProductMoments (fold A l) where
  const := fold_const a l
  add := fold_add a l
  scale := fun v _ p => fold_scale a l v p
  ind := fun {_ i} k p => fold_ind a l (all i) k p
  mono := fun _ => fold_mono a l

end Lift
theorem product_of_one (I : Type) [Fintype I] (h : ∃ A, OneMoments A) :
    ∃ E : Fn I → ℝ, ProductMoments E := by
  classical
  obtain ⟨A,a⟩ := h
  exact ⟨_,Lift.lift_moments a (Finset.univ : Finset I).toList (by simp)⟩

#print axioms Lift.lift_moments
#print axioms product_of_one
end LinearCode.Gauss