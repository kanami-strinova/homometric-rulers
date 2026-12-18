import Repair
import Binary
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
variable {X L : Type} [DecidableEq X] [Fintype X] [Fintype L] [AddCommGroup L]

local instance rowsEquiv : Fintype (X ≃ L) :=
  Fintype.ofInjective (fun r : X ≃ L => (r : X → L))
    (fun _ _ h => Equiv.ext (congrFun h))

/-- Fix every previously planted entry of a row. -/
def pool (F : Finset X) (r : X ≃ L) :=
  univ.filter fun s : X ≃ L => ∀ y ∈ F, s y = r y

def trouble (F : Finset X) (r : X ≃ L) (R : Finset X) :=
  (pool F r).filter fun s => ¬ R ⊆ F ∧ ∑ y ∈ R, s y = 0

theorem one_row (F : Finset X) (r : X ≃ L) (R S : Finset X)
    (fr : F ⊆ S) (rs : R ⊆ S) :
    (trouble F r R).card * (Fintype.card X - S.card) ≤ (pool F r).card := by
  by_cases h : R ⊆ F
  · simp [trouble,h]
  obtain ⟨y,hy,ny⟩ := not_subset.mp h
  let f := fun p : (X ≃ L) × X => (Equiv.swap y p.2).trans p.1
  let U := (trouble F r R) ×ˢ Sᶜ
  have onto : U.image f ⊆ pool F r := by
    refine image_subset_iff.mpr ?_
    rintro ⟨s,z⟩ he
    obtain ⟨hs,hz⟩ := mem_product.mp he
    have hp := (mem_filter.mp (mem_filter.mp hs).1).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro t ht
    have ty : t ≠ y := fun e => ny (e ▸ ht)
    have tz : t ≠ z := fun e => (mem_compl.mp hz) (e ▸ fr ht)
    change s (Equiv.swap y z t) = r t
    rw [Equiv.swap_apply_of_ne_of_ne ty tz, hp t ht]
  have inj : Set.InjOn f (↑U) := by
    rintro ⟨s,z⟩ hs ⟨t,w⟩ ht e
    obtain ⟨h1,h2⟩ := mem_product.mp hs
    obtain ⟨h3,h4⟩ := mem_product.mp ht
    have swap (x : X) : s (Equiv.swap y z x) = t (Equiv.swap y w x) :=
      congrArg (fun p : X ≃ L => p x) e
    obtain ⟨h5,h6⟩ := Avoidance.decode_row (not_mem_erase y R)
      (fun hz => mem_compl.mp h2 (rs (mem_of_mem_erase hz)))
      (fun hw => mem_compl.mp h4 (rs (mem_of_mem_erase hw)))
      ((add_sum_erase R s hy).trans (mem_filter.mp h1).2.2)
      ((add_sum_erase R t hy).trans (mem_filter.mp h3).2.2) swap
    exact Prod.ext h6 h5
  have c := card_le_card onto
  rw [card_image_iff.mpr inj] at c
  simpa only [U,card_product,card_compl] using c

def risk (F : Finset X) (r : X ≃ L) (S : Finset X) :=
  S.powerset.biUnion (trouble F r)

theorem scaled_union {α β : Type} [DecidableEq β] (T : Finset α) (B : α → Finset β)
    {q b : ℕ} (h : ∀ t ∈ T, (B t).card * q ≤ b) :
    (T.biUnion B).card * q ≤ T.card * b := by
  refine (Nat.mul_le_mul_right q card_biUnion_le).trans ?_
  rw [sum_mul]
  simpa only [smul_eq_mul] using (sum_le_card_nsmul T (fun t => (B t).card * q) b h)

theorem row_bound (F : Finset X) (r : X ≃ L) (S : Finset X)
    (fr : F ⊆ S) {m : ℕ} (sm : S.card ≤ m) (q : 2*m ≤ Fintype.card X) :
    (risk F r S).card * Fintype.card X ≤ 2 * 2^m * (pool F r).card := by
  have h := scaled_union S.powerset (trouble F r)
     (fun R hR => one_row F r R S fr (mem_powerset.mp hR))
  rw [card_powerset] at h
  have hc := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) sm))
  calc
    _ ≤ (risk F r S).card * (2 * (Fintype.card X - S.card)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((risk F r S).card * (Fintype.card X - S.card)) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hc

theorem choose_bound (t : ℕ) (A : Finset X) :
    (powersetCard t A).card ≤ Fintype.card X ^ t := by
  let f := fun g : Fin t → X => univ.image g
  have sub : powersetCard t A ⊆ univ.image f := by
    intro T ht
    let e := Fintype.equivFinOfCardEq (show Fintype.card T = t by
      rw [Fintype.card_coe, (mem_powersetCard.mp ht).2])
    refine mem_image.mpr ⟨fun i => (e.symm i).val, mem_univ _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e.symm i).property
    · intro hx
      exact mem_image.mpr ⟨e ⟨x,hx⟩, mem_univ _, by simp⟩
  simpa only [card_univ, Fintype.card_fun,Fintype.card_fin] using
    (card_le_card sub).trans card_image_le

end SRGAudit.Plant
