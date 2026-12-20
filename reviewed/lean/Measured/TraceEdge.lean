import TraceInsert
import WishBasic
open Finset Equiv Classical Matrix
noncomputable section
namespace PriorCheck.TraceGram
open Slot Wish
variable {n : ℕ} {D : Type} [Fintype D]
set_option maxHeartbeats 800000

def chain (A B : Mx D) (h : Fin n) (σ : Perm (Fin n)) (x : Fin n → D) :=
  ∏ i, (if i=h then B else A) (x (σ i)) (x i)

def closed (A : Mx D) (σ : Perm (Fin n)) (x : Fin n → D) :=
  ∏ i, A (x (σ i)) (x i)

lemma start_edge (A B : Mx D) (σ : Perm (Fin n)) (x : Fin n → D) :
    ∑ z, chain A B 0 (Perm.decomposeFin.symm (0,σ)) (Fin.cons z x) =
      B.trace * closed A σ x := by
  simp only [chain,Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ,swap_self,if_true, Fin.succ_ne_zero,
    if_false,Fin.cons_zero,Fin.cons_succ,refl_apply, ←sum_mul]
  rfl

lemma step_edge (A B : Mx D) (σ : Perm (Fin n)) (h : Fin n) (x : Fin n → D) :
    ∑ z, chain A B 0 (Perm.decomposeFin.symm ((σ h).succ,σ)) (Fin.cons z x) =
      chain A (B*A) h σ x := by
  let R := ∏ i ∈ univ.erase h, A (x (σ i)) (x i)
  have e (z : D) : chain A B 0 (Perm.decomposeFin.symm ((σ h).succ,σ)) (Fin.cons z x)
      = B (x (σ h)) z * (A z (x h) * R) := by
    rw [chain,Fin.prod_univ_succ]
    simp only [Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ,
      if_true,Fin.succ_ne_zero,if_false,Fin.cons_zero,Fin.cons_succ]
    rw [← mul_prod_erase _ _ (mem_univ h)]
    simp only [swap_apply_right,Fin.cons_zero]
    congr 2
    refine prod_congr rfl fun i hi => ?_
    have u : i ≠ h := (mem_erase.mp hi).1
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun q => u (σ.injective (Fin.succ_injective _ q))),Fin.cons_succ]
  simp only [e,←mul_assoc,←sum_mul]
  rw [chain,←mul_prod_erase _ _ (mem_univ h),if_pos rfl,Matrix.mul_apply]
  congr 1
  symm
  refine prod_congr rfl fun i hi => ?_
  rw [if_neg (mem_erase.mp hi).1]

def marked (a : ℕ) (A B : Mx D) (h : Fin n) : ℂ :=
  ∑ σ : Perm (Fin n), colouring a σ * ∑ x, chain A B h σ x

def total (a : ℕ) (A : Mx D) (n : ℕ) : ℂ :=
  ∑ σ : Perm (Fin n), colouring a σ * ∑ x, closed A σ x

lemma marked_same (a : ℕ) (A : Mx D) (h : Fin n) :
    marked a A A h = total a A n := by simp [marked,chain,total,closed]

lemma marked_move (a : ℕ) (A B : Mx D) (h : Fin n) (p : Perm (Fin n)) :
    marked a A B (p h) = marked a A B h := by
  unfold marked
  refine Fintype.sum_equiv (conjugate p) _ _ fun σ => ?_
  rw [colouring_conj]
  congr 1
  let e : (Fin n → D) ≃ (Fin n → D) :=
    ⟨fun x => x ∘ p,fun x => x ∘ p.symm,by intro x; funext i; simp,by intro x; funext i; simp⟩
  refine Fintype.sum_equiv e _ _ fun x => ?_
  unfold chain
  symm
  refine Fintype.prod_equiv p _ _ fun i => ?_
  have v : e x (conjugate p σ i) = x (σ (p i)) := by
    change x (p (p⁻¹ (σ (p i)))) = _
    simp
  simp only [v,Equiv.apply_eq_iff_eq]
  rfl

#print axioms step_edge
#print axioms marked_move
end PriorCheck.TraceGram