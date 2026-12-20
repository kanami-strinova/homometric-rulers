import ShapeSeries
open Finset Classical
noncomputable section
namespace PriorCheck.Branch
variable {a l : ℕ}

def earlier (t : Fin l → Fin a) (i : Fin l) :=
  (univ.filter fun j => j < i ∧ t j = t i).card

def wt (N : ℕ) (t : Fin l → Fin a) := ∏ i, (N + earlier t i)

lemma allFin (n : ℕ) :
    (univ : Finset (Fin (n+1))) = insert (Fin.last n) (univ.image Fin.castSucc) := by
  ext i
  simp only [mem_univ,true_iff,mem_insert,mem_image,true_and]
  by_cases h : i.val = n
  · exact Or.inl (Fin.ext h)
  exact Or.inr ⟨⟨i,by omega⟩,rfl⟩

lemma noLast (n : ℕ) : Fin.last n ∉ (univ.image (Fin.castSucc : Fin n → Fin (n+1))) := by
  simp only [mem_image,not_exists,mem_univ,true_and]
  intro i h
  have e : i.val = n := congrArg Fin.val h
  omega

def push (x : Fin a) (t : Fin l → Fin a) : Fin (l+1) → Fin a :=
  Fin.snoc (α := fun _ => Fin a) t x

@[simp] lemma push_cast (x : Fin a) (t : Fin l → Fin a) (i : Fin l) :
    push x t i.castSucc = t i := Fin.snoc_castSucc (α:=fun _ => Fin a) _ _ _

@[simp] lemma push_last (x : Fin a) (t : Fin l → Fin a) :
    push x t (Fin.last l) = x := Fin.snoc_last (α:=fun _ => Fin a) _ _

lemma prior (t : Fin l → Fin a) (x : Fin a) (i : Fin (l+1)) :
    earlier (push x t) i = ∑ j, if j.castSucc < i ∧ t j = push x t i then 1 else 0 := by
  unfold earlier
  rw [card_eq_sum_ones, sum_filter,allFin,sum_insert (noLast _),sum_image (Fin.castSucc_injective l).injOn]
  have h : ¬Fin.last l < i := not_lt_of_ge (Fin.le_last i)
  simp [h]

lemma wt_push (N : ℕ) (x : Fin a) (t : Fin l → Fin a) :
    wt N (push x t) = (N + ∑ j, if t j = x then 1 else 0) * wt N t := by
  unfold wt
  rw [allFin,prod_insert (noLast _),prod_image (Fin.castSucc_injective l).injOn]
  congr 1
  · simp [prior,Fin.castSucc_lt_last]
  · refine prod_congr rfl fun i _ => ?_
    rw [prior]
    simp [earlier]

lemma wt_step (N : ℕ) (t : Fin l → Fin a) :
    (∑ x, wt N (push x t)) = (a*N+l)*wt N t := by
  simp only [wt_push, ← sum_mul, sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x j => if t j = x then 1 else (0:ℕ))]
  simp

theorem total (N a l : ℕ) :
    (∑ t : Fin l → Fin a, wt N t) = (a*N).ascFactorial l := by
  induction l with
  | zero => simp [wt]
  | succ l ih =>
    have e := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (l+1) => Fin a))
      (fun z => wt N (push z.1 z.2)) (wt N) (fun _ => rfl)
    rw [← e,Fintype.sum_prod_type,sum_comm]
    simp only [wt_step,←mul_sum,ih,Nat.ascFactorial_succ]

#print axioms total
end PriorCheck.Branch