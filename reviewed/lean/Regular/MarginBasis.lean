import MarginInjective
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {n m : ℕ}

lemma core_transport {A B : Pattern n} (sa : Simple A) (hb : Core B)
    (h : (isos A B).Nonempty) : Core A := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hi,eq⟩ := mem_isos.mp hf
  have onto := Finite.surjective_of_injective hi
  refine ⟨sa.1,sa.2.2,sa.2.1,?_,?_⟩
  · intro i j U start step
    have c : ∃ x, f x = f j ∧ U x := by
      refine hb.conn (f i) (f j) (fun y => ∃ x, f x = y ∧ U x) ⟨i,rfl,start⟩ ?_
      rintro z y ⟨x,rfl,hx⟩ ne edge
      obtain ⟨w,rfl⟩ := onto y
      exact ⟨w,rfl,step x w hx (fun e => ne (congrArg f e)) ((eq x w).trans edge)⟩
    obtain ⟨x,he,hx⟩ := c
    exact hi he ▸ hx
  · intro i
    have sub : neigh B (f i) ⊆ (neigh A i).image f := by
      intro y hy
      obtain ⟨j,rfl⟩ := onto y
      obtain ⟨ne,edge⟩ := in_neigh.mp hy
      exact mem_image.mpr ⟨j,in_neigh.mpr ⟨fun e => ne (congrArg f e),(eq _ _).trans edge⟩,rfl⟩
    exact (hb.degree _).trans ((card_le_card sub).trans card_image_le)

abbrev Hosts (n m : ℕ) := List ↥(types n) → Points m → Points m → ℤ
def increment (W : Hosts n m) (j : ↥(types n)) (F : ↥(graphs n)) : ℤ :=
  (countType (W []) F.val : ℤ) - countType (W [j]) F.val
def multiple (n m : ℕ) : ℤ := 2 * ((2:ℤ)^m)^n

theorem increment_transform (W : Hosts n m) (p : ∀ ms, regular (W ms))
    (j : ↥(types n)) (A : Pattern n) : coord (increment W j) A =
      histogram upper A (W []) - histogram upper A (W [j]) := by
  rw [hist_expansion (p []).1,hist_expansion (p [j]).1,← sum_sub_distrib]
  simp only [coord,increment,sub_mul]
  exact (graphs n).sum_attach (fun F =>
    (countType (W []) F : ℤ) * kernel upper A F - countType (W [j]) F * kernel upper A F)

theorem simultaneously (hn : 4 ≤ n) (big : threshold ((types n).card*n) n ≤ m) :
    ∃ W : Hosts n m, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ k < n, ∀ F : SignGraph k, countType (W []) F = countType (W [j]) F) ∧
      ∀ A : Pattern n, Simple A → ∀ j : ↥(types n),
        coord (increment W j) A = if copiesOf A = j.val then multiple n m else 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨W,p,h⟩ := host_family (@rep n) rep_core (m := m)
    (by rw [Fintype.card_coe];exact big)
  refine ⟨W,p,fun j => (h [] [j] (by simp) (by simp)).1,?_⟩
  intro A ha j
  rw [increment_transform W p,
    (h [] [j] (by simp) (by simp)).2 A ha.1 ha.2.1 ha.2.2]
  have hit : (isos A (rep j)).Nonempty ↔ copiesOf A = j.val := by
    rw [orbit_eq ha (rep_core j).simple,rep_eq]
  by_cases e : copiesOf A = j.val <;> simp [isoBalance,hit,e,multiple]

lemma transform_combination (W : Hosts n m) (A : Pattern n) (z : ↥(types n) → ℤ) :
    coord (fun F => ∑ j, z j * increment W j F) A =
      ∑ j, z j * coord (increment W j) A := by
  simp only [coord,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

theorem orbit_coord (v : ↥(graphs n) → ℤ) (A B : Pattern n)
    (e : copiesOf A = copiesOf B) : coord v A = coord v B := by
  simp only [coord,kernel,e]

/-- Single host and fixed lower profiles. Its increments are independent, every
    column satisfies the forbidden-coordinate equations, and the same columns
    recover every admissible integer vector after multiplying by 2 q^n. -/
theorem basis (hn : 4 ≤ n) (big : threshold ((types n).card*n) n ≤ m) :
    ∃ W : Hosts n m, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ k < n, ∀ F : SignGraph k, countType (W []) F = countType (W [j]) F) ∧
      (∀ j, ∀ A : Pattern n, Simple A → ¬ Core A → coord (increment W j) A = 0) ∧
      (∀ z : ↥(types n) → ℤ, (∀ F, (∑ j, z j * increment W j F) = 0) → ∀ j, z j = 0) ∧
      ∀ v : ↥(graphs n) → ℤ, (∀ A, Simple A → ¬ Core A → coord v A = 0) →
        ∀ F, multiple n m * v F = ∑ j, coord v (rep j) * increment W j F := by
  obtain ⟨W,p,lo,eq⟩ := simultaneously hn big
  have noncore (j : ↥(types n)) (A : Pattern n) (s : Simple A)
      (nc : ¬ Core A) : coord (increment W j) A = 0 := by
    rw [eq A s j]
    apply if_neg
    intro t
    exact nc (core_transport s (rep_core j)
      ((orbit_eq s (rep_core j).simple).mpr (t.trans (rep_eq j).symm)))
  have axis (i j : ↥(types n)) : coord (increment W j) (rep i) =
      if i = j then multiple n m else 0 := by
    rw [eq _ (rep_core i).simple j,rep_eq]
    simp only [Subtype.val_inj]
  refine ⟨W,p,lo,noncore,?_,?_⟩
  · intro z relation i
    have e := transform_combination W (rep i) z
    simp only [relation,axis,mul_ite,mul_zero,Fintype.sum_ite_eq] at e
    have zero : coord (fun _ : ↥(graphs n) => 0) (rep i) = 0 := by simp [coord]
    rw [zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (by unfold multiple;positivity)
  · intro v vanish
    have transformed (A : Pattern n) (ha : Simple A) :
        coord (fun F => multiple n m * v F) A =
        coord (fun F => ∑ j, coord v (rep j) * increment W j F) A := by
      have scale : coord (fun F => multiple n m * v F) A = multiple n m * coord v A :=
        by simp only [coord,mul_assoc,mul_sum]
      rw [scale,transform_combination]
      by_cases c : Core A
      · let i : ↥(types n) := ⟨copiesOf A,orbit_in c⟩
        have e : copiesOf A = copiesOf (rep i) := (rep_eq i).symm
        rw [orbit_coord v _ _ e]
        have ev (j : ↥(types n)) := orbit_coord (increment W j) A _ e
        simp only [ev,axis,mul_ite,mul_zero,Fintype.sum_ite_eq]
        ring
      · rw [vanish A ha c,mul_zero]
        exact (sum_eq_zero (fun j _ => by rw [noncore j A ha c,mul_zero])).symm
    exact congrFun (coord_unique _ _ transformed)

#print axioms core_transport
#print axioms simultaneously
#print axioms basis
end SRGAudit.Plant
