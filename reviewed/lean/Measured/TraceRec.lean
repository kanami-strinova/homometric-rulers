import TraceEdge
open Finset Equiv Classical Matrix
noncomputable section
namespace PriorCheck.TraceGram
open Slot Wish
variable {D : Type} [Fintype D]
set_option maxHeartbeats 1200000

lemma split_perms (n : ℕ) (F : Perm (Fin (n+1)) → ℂ) :
    ∑ p, F p = ∑ σ : Perm (Fin n), (F (Perm.decomposeFin.symm (0,σ)) +
      ∑ i : Fin n, F (Perm.decomposeFin.symm ((σ i).succ,σ))) := by
  rw [← Equiv.sum_comp (Perm.decomposeFin (n:=n)).symm F,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.sum_univ_succ]
  exact congrArg (_ + ·) (Equiv.sum_comp σ (fun i => F (Perm.decomposeFin.symm (i.succ,σ)))).symm

/-- Following a marked edge either closes its cycle or replaces the edge
    by its product with one more matrix. -/
lemma peel (a n : ℕ) (A B : Mx D) :
    marked a A B (0 : Fin (n+1)) =
    a * B.trace * total a A n + ∑ i : Fin n, marked a A (B*A) i := by
  unfold marked total
  rw [split_perms,mul_sum,sum_comm (s:=@univ (Fin n) _),←sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  · rw [colouring_start,words]
    simp_rw [start_edge,← mul_sum]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [colouring_step,words]
    simp_rw [step_edge]

lemma total_zero (a : ℕ) (A : Mx D) : total a A 0 = 1 := by
  simp [total,colouring,closed,Fintype.sum_unique]

def normTotal (a : ℕ) (A : Mx D) (n : ℕ) := total a A n / n.factorial

lemma normalized_peel (a n : ℕ) (A B : Mx D) :
    marked a A B (0 : Fin (n+1)) / n.factorial =
      a * ∑ j ∈ range (n+1), (B*A^j).trace * normTotal a A (n-j) := by
  induction n generalizing B with
  | zero => simp [peel,normTotal, mul_assoc]
  | succ n ih =>
    have e (i : Fin (n+1)) :
        marked a A (B*A) i = marked a A (B*A) (0 : Fin (n+1)) := by
      simpa only [swap_apply_left] using
        marked_move a A (B*A) (0 : Fin (n+1)) (swap 0 i)
    rw [peel, sum_congr rfl (fun i _ => e i), sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,add_div,sum_range_succ',mul_add]
    simp only [Nat.sub_zero,pow_zero,mul_one,Nat.succ_sub_succ_eq_sub]
    have ne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have shift (j : ℕ) : B*A^(j+1) = (B*A)*A^j := by rw [pow_succ',Matrix.mul_assoc]
    simp_rw [shift,← ih]
    unfold normTotal
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    field_simp
    ring

theorem trace_recurrence (a : ℕ) (A : Mx D) (n : ℕ) :
    (↑(n+1:ℕ):ℂ) * normTotal a A (n+1) =
    a * ∑ j ∈ range (n+1), (A^(j+1)).trace * normTotal a A (n-j) := by
  have h := normalized_peel a n A A
  simp only [marked_same,← pow_succ'] at h
  rw [←h,normTotal,Nat.factorial_succ,Nat.cast_mul]
  have ne : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [←mul_div_assoc, mul_div_mul_left _ _ ne]

#print axioms peel
#print axioms trace_recurrence
end PriorCheck.TraceGram