import SlotCycles
import Mathlib.GroupTheory.Perm.Fin
open Finset Equiv Classical
noncomputable section
namespace PriorCheck.TraceGram
open Slot
variable {n : ℕ} {D : Type} [Fintype D]
set_option maxHeartbeats 650000

lemma words (F : (Fin (n+1) → D) → ℂ) :
    ∑ w, F w = ∑ x : Fin n → D, ∑ d, F (Fin.cons d x) := by
  let e : D × (Fin n → D) ≃ (Fin (n+1) → D) := Fin.consEquiv (fun _ => D)
  rw [← Fintype.sum_equiv e (F ∘ e) F (fun _ => rfl), Fintype.sum_prod_type, sum_comm]
  rfl

omit [Fintype D] in
lemma start_fixed (σ : Perm (Fin n)) (z : D) (x : Fin n → D) :
    Fin.cons z x ∘ Perm.decomposeFin.symm (0,σ) = Fin.cons z x ↔ x ∘ σ = x := by
  rw [funext_iff,Fin.forall_fin_succ,funext_iff]
  simp [Function.comp_def]

omit [Fintype D] in
lemma step_fixed (σ : Perm (Fin n)) (j : Fin n) (z : D) (x : Fin n → D) :
    Fin.cons z x ∘ Perm.decomposeFin.symm (j.succ,σ) = Fin.cons z x ↔
      z = x j ∧ x ∘ σ = x := by
  have atzero : (Fin.cons z x ∘ Perm.decomposeFin.symm (j.succ,σ)) 0 = x j := by simp
  have e (i : Fin n) (h : z = x j) :
      (Fin.cons z x ∘ Perm.decomposeFin.symm (j.succ,σ)) i.succ = x (σ i) := by
    simp only [Function.comp_apply, Perm.decomposeFin_symm_apply_succ]
    by_cases u : σ i = j
    · simp [u,h]
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun q => u (Fin.succ_injective _ q))]
      simp
  constructor
  · intro h
    have a : z = x j := by simpa only [atzero,Fin.cons_zero] using (congrFun h 0).symm
    refine ⟨a,funext fun i => ?_⟩
    have v := congrFun h i.succ
    rw [e i a,Fin.cons_succ] at v
    exact v
  rintro ⟨a,b⟩
  rw [funext_iff,Fin.forall_fin_succ,atzero,Fin.cons_zero]
  exact ⟨a.symm,fun i => by rw [e i a,Fin.cons_succ]; exact congrFun b i⟩

theorem colouring_start (a : ℕ) (σ : Perm (Fin n)) :
    colouring a (Perm.decomposeFin.symm (0,σ)) = (a:ℂ) * colouring a σ := by
  unfold colouring
  rw [words,mul_sum]
  simp [start_fixed]

theorem colouring_step (a : ℕ) (σ : Perm (Fin n)) (j : Fin n) :
    colouring a (Perm.decomposeFin.symm (j.succ,σ)) = colouring a σ := by
  unfold colouring
  rw [words]
  simp only [step_fixed,ite_and]
  simp

#print axioms colouring_start
#print axioms colouring_step
end PriorCheck.TraceGram