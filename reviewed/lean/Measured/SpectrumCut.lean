import SpectrumPositive
import SpectrumJucys

/-! A collision of colours inside any forbidden set supplies a transposition
   that negates the opposite symmetrizer. -/
namespace PriorCheck.Slot
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]

theorem annihilate (alt : Bool) {b : Finset S} {i j : S} (hi : i ∈ b) (hj : j ∈ b)
    {g : Tensor S D} (hg : act alt (Equiv.swap i j) g = -g) (u v : S → D) :
    test alt b g u v = 0 := by
  have hmul (q : Equiv.Perm S) (hq : q ∈ subgroupSlots b) :
      q * Equiv.swap i j ∈ subgroupSlots b := by
    apply slot_mem.mpr
    intro x hx
    have hxi : x ≠ i := fun h => hx (h.symm ▸ hi)
    have hxj : x ≠ j := fun h => hx (h.symm ▸ hj)
    change q (Equiv.swap i j x) = x
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj,slot_mem.mp hq _ hx]
  have hneg : -test alt b g u v = test alt b g u v := by
    change -(∑ q ∈ subgroupSlots b, act alt q g (u,v)) =
      ∑ q ∈ subgroupSlots b, act alt q g (u,v)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun q => q * Equiv.swap i j) (fun q => q * Equiv.swap i j)
      hmul hmul (fun _ _ => by simp [mul_assoc]) (fun _ _ => by simp [mul_assoc]) ?_
    intro q _
    rw [act_mul,hg,map_neg]
    rfl
  apply Complex.ext
  · have h := congrArg Complex.re hneg
    rw [Complex.neg_re] at h
    rw [Complex.zero_re]
    linarith
  · have h := congrArg Complex.im hneg
    rw [Complex.neg_im] at h
    rw [Complex.zero_im]
    linarith

theorem average_cut (alt : Bool) {m : ℕ} (s : Finset S) (c : S → Fin m)
    (f : Tensor S D) : average alt s c f ∈ cutoff (!alt) m s := by
  intro b hb hc u v
  obtain ⟨i,hi,j,hj,hne,hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=b) (t:=Finset.univ) (f:=c) (by simp [hc]) (fun _ _ => Finset.mem_univ _)
  have hfix : Equiv.swap i j ∈ fixers s c := by
    refine Finset.mem_filter.mpr ⟨slot_mem.mpr ?_,?_⟩
    · intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ hb hi))
        (fun h => hx (h.symm ▸ hb hj))
    · simpa using (fixed_swap c (q:=1) (i:=i) (j:=j) rfl).mpr ⟨rfl,hij⟩
  have ha := average_fixed alt s c hfix f
  apply annihilate (!alt) hi hj _ u v
  cases alt
  · rw [Bool.not_false,act_swap_sign hne,ha]
  · rw [act_swap_sign hne] at ha
    exact neg_eq_iff_eq_neg.mp ha

theorem raw_cut (alt : Bool) (m : ℕ) (s : Finset S) (f : Tensor S D) :
    raw alt m s f ∈ cutoff (!alt) m s := by
  rw [raw_average]
  exact Submodule.sum_mem _ fun c _ => average_cut alt s c f

#print axioms raw_cut
end PriorCheck.Slot
