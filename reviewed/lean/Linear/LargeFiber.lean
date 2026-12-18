import Bits
namespace LinearCode
open Finset
variable {k r : ℕ}

abbrev Cols (k r : ℕ) := Fin k → Vec k r
def full (C : Cols k r) := ∀ x, ev C x = 0 → x = 0
instance (C : Cols k r) : Decidable (full C) := by unfold full; infer_instance
lemma inj_col {C : Cols k r} (h : full C) : Function.Injective (ev C) := by
  intro x y e
  have h0 := h (x+y) (by rw [add_ev doubleV,e,doubleV])
  exact add_right_cancel (h0.trans (doubleX y).symm)

lemma bad_size (k r : ℕ) :
    Fintype.card {C : Cols k r // ¬full C} * Fintype.card (Vec k r) ≤
    Fintype.card (X k) * Fintype.card (Cols k r) := by
  classical
  have wit (b : {C : Cols k r // ¬full C}) : ∃ x : X k, x ≠ 0 ∧ ev b.val x = 0 := by
    have h := b.property
    unfold full at h
    by_contra! hn
    exact h (fun x e => by by_contra hx; exact hn x hx e)
  let x := fun b => Classical.choose (wit b)
  have hx (b) : x b ≠ 0 ∧ ev b.val (x b) = 0 := Classical.choose_spec (wit b)
  let f : X k → Vec k r → Cols k r := fun y => if h : y ≠ 0 then
    Classical.choose (ev_change (W:=Vec k r) y h) else fun _ => 0
  have apply_f (y : X k) (hy : y ≠ 0) (v : Vec k r) : ev (f y v) y = v := by
    unfold f
    rw [dif_pos hy]
    exact Classical.choose_spec (ev_change (W:=Vec k r) y hy) v
  let F : {C : Cols k r // ¬full C} × Vec k r → X k × Cols k r :=
    fun p => (x p.1,p.1.val + f (x p.1) p.2)
  have hf : Function.Injective F := by
    rintro ⟨b,v⟩ ⟨c,w⟩ e
    have ex : x b = x c := congrArg Prod.fst e
    have ec : b.val + f (x b) v = c.val + f (x c) w := congrArg Prod.snd e
    have t := congrArg (fun a => ev a (x b)) ec
    simp only [ev_add,(hx b).2,apply_f _ (hx b).1,zero_add] at t
    rw [ex,(hx c).2,apply_f _ (hx c).1,zero_add] at t
    rw [ex,t] at ec
    exact Prod.ext (Subtype.ext (add_right_cancel ec)) t
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective F hf

theorem many_injective (k r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (Cols k r) ≤ 2 * Fintype.card {C : Cols k r // full C} := by
  have h := bad_size k r
  have hk : 2 * Fintype.card (X k) ≤ Fintype.card (Vec k r) := by
    rw [sizeX,sizeVec,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g := (Nat.mul_le_mul_left _ hk).trans h
  rw [←mul_assoc,mul_comm _ (Fintype.card (X k))] at g
  have b := Nat.le_of_mul_le_mul_left g (Fintype.card_pos (α:= X k))
  rw [Fintype.card_subtype_compl] at b
  omega
#print axioms many_injective
end LinearCode
