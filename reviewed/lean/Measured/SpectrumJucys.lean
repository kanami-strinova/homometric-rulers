import SpectrumPositive
import Mathlib.Analysis.InnerProductSpace.Symmetric

namespace PriorCheck.Slot

variable {S D : Type} [DecidableEq S] [Fintype S] [Fintype D]

noncomputable def jucys (i : S) (s : Finset S) : Module.End ℂ (Tensor S D) :=
  ∑ j ∈ s, act false (Equiv.swap i j)

theorem jucys_apply (i : S) (s : Finset S) (f : Tensor S D) :
    jucys i s f = ∑ j ∈ s, act false (Equiv.swap i j) f := by
  rw [jucys,LinearMap.sum_apply]

theorem jucys_symmetric (i : S) (s : Finset S) :
    (jucys i s : Module.End ℂ (Tensor S D)).IsSymmetric := by
  intro f g
  rw [jucys_apply,jucys_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [act_inner]; simp

theorem jucys_stabilizer {i : S} {s : Finset S} {p : Equiv.Perm S}
    (hi : i ∉ s) (hp : p ∈ subgroupSlots s) (f : Tensor S D) :
    act false p (jucys i s f) = jucys i s (act false p f) := by
  rw [jucys_apply,jucys_apply,map_sum]
  have hp' : p⁻¹ ∈ subgroupSlots s := slot_mem.mpr fun x hx =>
    p.injective (by rw [Equiv.Perm.apply_inv_self, slot_mem.mp hp _ hx])
  refine Finset.sum_nbij' p (p⁻¹ : Equiv.Perm S) (fun _ h => slot_maps hp h) (fun _ h => slot_maps hp' h)
    (fun _ _ => p.symm_apply_apply _) (fun _ _ => p.apply_symm_apply _) ?_
  intro j _
  rw [← act_mul,← act_mul,Equiv.mul_swap_eq_swap_mul,slot_mem.mp hp _ hi]

theorem jucys_commute {i j : S} {s t : Finset S}
    (hj : j ∉ t) (hi : i ∈ t) (hst : s ⊆ t) :
    Commute (jucys i s : Module.End ℂ (Tensor S D)) (jucys j t) := by
  apply LinearMap.ext
  intro f
  change jucys i s (jucys j t f) = jucys j t (jucys i s f)
  rw [jucys_apply,jucys_apply i s f,map_sum]
  refine Finset.sum_congr rfl fun k hk => jucys_stabilizer hj (slot_mem.mpr ?_) f
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e.symm ▸ hi)) (fun e => hx (e.symm ▸ hst hk))

theorem act_swap_sign {i j : S} (h : i ≠ j) (f : Tensor S D) :
    act true (Equiv.swap i j) f = -act false (Equiv.swap i j) f := by
  ext x
  change weight true (Equiv.swap i j) * f _ = -(weight false (Equiv.swap i j) * f _)
  simp [weight,Equiv.Perm.sign_swap h]

theorem raw_insert_sign (a : ℕ) {i : S} {s : Finset S} (hi : i ∉ s) (f : Tensor S D) :
    (a:ℂ) • raw true a (insert i s) f = (a:ℂ) • raw true a s f -
      jucys i s (raw true a s f) := by
  rw [raw_insert true a hi,jucys_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => act_swap_sign (i:=i) (j:=j) (fun h => hi (h.symm ▸ hj)) _

#print axioms jucys_commute
#print axioms jucys_symmetric
#print axioms raw_insert_sign
end PriorCheck.Slot
