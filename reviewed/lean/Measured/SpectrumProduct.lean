import SpectrumJoint

namespace PriorCheck.Slot
variable {S D : Type} [LinearOrder S] [Fintype S] [Fintype D]

def initial (s : Finset S) : Prop := ∀ i ∈ s, ∀ j : S, j < i → j ∈ s

def factor (alt : Bool) (a : ℕ) (χ : S → ℂ) (i : S) : ℝ :=
  if alt then (a:ℝ) - (χ i).re else (a:ℝ) + (χ i).re

theorem raw_empty (alt : Bool) (a : ℕ) (f : Tensor S D) :
    raw alt a ∅ f = ((a:ℂ)^Fintype.card S) • f := by
  have hh : subgroupSlots (∅ : Finset S) = {1} := by
    ext p
    rw [slot_mem,Finset.mem_singleton]
    exact ⟨fun h => Equiv.ext fun i => h i (by simp), fun h => h ▸ fun _ _ => rfl⟩
  have hc : colouring a (1 : Equiv.Perm S) = (a:ℂ)^Fintype.card S := by
    have he (c : S → Fin a) : c ∘ (1 : Equiv.Perm S) = c := rfl
    simp [colouring,he,Fintype.card_fun]
  have h1 : act alt 1 f = f := by
    ext x
    change weight alt (1 : Equiv.Perm S) * f x = f x
    simp [weight]
  rw [raw,hh,Finset.sum_singleton,hc,h1]

theorem raw_step (alt : Bool) (a : ℕ) {χ : S → ℂ} {f : Tensor S D}
    (hf : f ∈ joint χ) (hn : f ≠ 0) (i : S) (c : ℂ) (hc : raw alt a (before i) f = c • f) :
    (a:ℂ) • raw alt a (insert i (before i)) f = ((factor alt a χ i : ℂ) * c) • f := by
  have hi : i ∉ before i := fun h => lt_irrefl i (mem_before.mp h)
  cases alt
  · rw [raw_insert false a hi,← jucys_apply,hc,map_smul,chain_real hf hn,smul_smul,smul_smul,
      ← add_smul]
    congr 1
    simp [factor,mul_add,mul_comm]
  · rw [raw_insert_sign a hi,hc,map_smul,chain_real hf hn,smul_smul,smul_smul,← sub_smul]
    congr 1
    simp [factor,mul_sub,mul_comm]

theorem raw_product (alt : Bool) {a : ℕ} (ha : 0 < a) {χ : S → ℂ} {f : Tensor S D}
    (hf : f ∈ joint χ) (hn : f ≠ 0) (s : Finset S) (hs : initial s) :
    raw alt a s f = ((a:ℂ)^(Fintype.card S-s.card) *
      ((∏ j ∈ s, factor alt a χ j : ℝ) : ℂ)) • f := by
  induction s using Finset.induction_on_max with
  | h0 => simp [raw_empty]
  | step i s hl ih =>
    have hi : i ∉ s := fun h => lt_irrefl i (hl i h)
    have he : s = before i := by
      ext j
      rw [mem_before]
      exact ⟨hl j,fun h => (Finset.mem_insert.mp (hs i (Finset.mem_insert_self _ _) j h)).resolve_left
        (ne_of_lt h)⟩
    have hs' : initial s := by
      intro j hj k hk
      rw [he,mem_before]
      exact hk.trans (hl j hj)
    have hcard := Finset.card_le_univ (insert i s)
    rw [Finset.card_insert_of_not_mem hi] at hcard
    apply smul_right_injective (M:=Tensor S D) (show (a:ℂ) ≠ 0 by exact_mod_cast ha.ne')
    dsimp only
    have hstep := ih hs'
    have e : Fintype.card S - s.card = Fintype.card S - (s.card+1) + 1 := by omega
    rw [Finset.card_insert_of_not_mem hi, Finset.prod_insert hi, smul_smul]
    rw [e,pow_succ] at hstep
    rw [he] at hstep ⊢
    rw [raw_step alt a hf hn i _ hstep,Complex.ofReal_mul]
    congr 1
    ring

theorem raw_full (alt : Bool) {a : ℕ} (ha : 0 < a) {χ : S → ℂ} {f : Tensor S D}
    (hf : f ∈ joint χ) (hn : f ≠ 0) :
    raw alt a Finset.univ f = ((∏ j, factor alt a χ j : ℝ) : ℂ) • f := by
  simpa using raw_product alt ha hf hn Finset.univ (fun _ _ _ _ => Finset.mem_univ _)

#print axioms raw_full
end PriorCheck.Slot
