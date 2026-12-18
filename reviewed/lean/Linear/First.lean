import Moments
import Mathlib.Tactic.FieldSimp
open Finset
noncomputable section
namespace LinearCode.Law
variable {V B : Type} [Zero V] [Fintype V] [DecidableEq V] [Fintype B]

lemma other {u : V} (hu : u ≠ 0) (hp : 1 < P V) :
    ∃ v : V, v ≠ 0 ∧ u ≠ v := by
  have h : 1 < (rows V).card := by unfold P at hp; exact_mod_cast hp
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((rows V).erase u).card by
    rw [card_erase_of_mem (show u ∈ rows V by simp [rows,hu])]; omega)
  exact ⟨v,(mem_erase.mp (mem_erase.mp hv).2).1,Ne.symm (mem_erase.mp hv).1⟩

variable {F : B → V → V}
lemma mean_eq (hs : PairSymm F) (hp : 1 < P V) (y : V) {u v : V}
    (hu : u ≠ 0) (hv : v ≠ 0) : mean F u y = mean F v y := by
  obtain ⟨x,hx,ux⟩ := other hu hp
  obtain ⟨z,hz,vz⟩ := other hv hp
  obtain ⟨p,_,e,_,⟨f,he⟩,_⟩ := hs u x v z hu hx hv hz ux vz
  unfold mean
  rw [← Equiv.sum_comp f (fun b => H F b u y)]
  simp only [H,he,e]

lemma mean_output (hs : PairSymm F) (hp : 1 < P V) (u : V) {y z : V}
    (hy : y ≠ 0) (hz : z ≠ 0) : mean F u y = mean F u z := by
  obtain ⟨x,hx,yx⟩ := other hy hp
  obtain ⟨t,ht,zt⟩ := other hz hp
  obtain ⟨p,_,e,_,_,⟨f,he⟩⟩ := hs y x z t hy hx hz ht yx zt
  unfold mean
  rw [← Equiv.sum_comp f (fun b => H F b u z),←e]
  simp only [H,he,Equiv.apply_eq_iff_eq]

lemma numpos (B : Type) [Fintype B] [Nonempty B] : 0 < num B := by
  unfold num; exact_mod_cast Fintype.card_pos

variable [Nonempty B]
omit [Zero V] in
lemma mean_sum (F : B → V → V) (u : V) : ∑ y, mean F u y = 1 := by
  unfold mean
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_comm,←div_eq_mul_inv]
  have h (b : B) : ∑ y, H F b u y = 1 := by simp [H]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self (numpos B).ne'

omit [Zero V] [Fintype V] in
lemma sum_H (F : B → V → V) (u y : V) :
    ∑ b, H F b u y = num B * mean F u y := by
  rw [mean,mul_div_cancel₀ _ (numpos B).ne']

lemma mean0 (hs : PairSymm F) (hp : 1 < P V) {q : ℝ} (hz : ∀ b, S F b 0 = q-1)
    {u : V} (hu : u ≠ 0) : P V * mean F u 0 = q-1 := by
  have he : ∑ x ∈ rows V, mean F x 0 = P V * mean F u 0 := by
    rw [sum_congr rfl (g:=fun _ => mean F u 0)
      (fun x hx => mean_eq hs hp 0 (mem_erase.mp hx).1 hu),sum_const,nsmul_eq_mul]
  rw [←he]
  unfold mean
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_comm,←div_eq_mul_inv]
  change (∑ b, S F b 0) / num B = _
  simp only [hz,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (numpos B).ne'

lemma mean_other (hs : PairSymm F) (hp : 1 < P V) {q : ℝ} (hz : ∀ b, S F b 0 = q-1)
    {u y : V} (hu : u ≠ 0) (hy : y ≠ 0) :
    P V * (P V * mean F u y) = P V+1-q := by
  have e : ∑ z ∈ rows V, mean F u z = P V*mean F u y := by
    rw [sum_congr rfl (g:=fun _ => mean F u y)
      (fun z hz' => mean_output hs hp u (mem_erase.mp hz').1 hy),sum_const,nsmul_eq_mul]
  have h := sum_erase_add _ (mean F u) (mem_univ (0:V))
  rw [mean_sum] at h
  change (∑ z ∈ rows V, mean F u z) + mean F u 0 = 1 at h
  rw [e] at h
  linarith only [congrArg (fun t => P V * t) h,mean0 hs hp hz hu]

#print axioms mean0
#print axioms mean_other
end LinearCode.Law
