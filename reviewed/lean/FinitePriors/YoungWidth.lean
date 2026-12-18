import YoungInverse
open Finset Classical
noncomputable section
namespace PriorCheck.Walk
variable {b d : ℕ}

def conjugate (d : ℕ) (lam : Fin b → ℕ) (j : Fin d) :=
  (univ.filter fun i => j.val < lam i).card

lemma conjugate_mono (d : ℕ) (lam : Fin b → ℕ) : Antitone (conjugate d lam) := by
  intro i j h
  refine card_le_card fun k hk => ?_
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt h (mem_filter.mp hk).2⟩

lemma box_iff (lam : Fin b → ℕ) (mono : Antitone lam) (i : Fin b) (j : Fin d) :
    j.val < lam i ↔ i.val < conjugate d lam j := by
  constructor
  · intro h
    let f : Fin (i.val+1) → Fin b := fun k => ⟨k.val,by omega⟩
    have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val b) e)
    have sub : univ.image f ⊆ univ.filter (fun t => j.val < lam t) := by
      intro t ht
      obtain ⟨k,_,rfl⟩ := mem_image.mp ht
      have e : f k ≤ i := show k.val ≤ i.val from Nat.le_of_lt_succ k.isLt
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le h (mono e)⟩
    have a := card_le_card sub
    rw [card_image_of_injective _ inj, card_univ,Fintype.card_fin] at a
    exact a
  · contrapose!
    intro h
    unfold conjugate
    rw [← card_range i.val]
    refine card_le_card_of_injOn Fin.val ?_ ?_
    · intro k hk
      refine mem_range.mpr ?_
      exact lt_of_not_ge fun hn => not_le.mpr (mem_filter.mp hk).2 ((mono (show i ≤ k from hn)).trans h)
    · exact fun _ _ _ _ e => Fin.ext e

lemma area_conj (lam : Fin b → ℕ) (fits : ∀ i, lam i ≤ d) :
    area (conjugate d lam) = area lam := by
  have val (i : Fin b) : (∑ j : Fin d, if j.val < lam i then 1 else 0) = lam i := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    conv_rhs => rw [←card_range (lam i)]
    apply card_bij (fun j _ => j.val)
    · intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    · exact fun _ _ _ _ e => Fin.ext e
    · intro k hk
      have e := mem_range.mp hk
      exact ⟨⟨k,lt_of_lt_of_le e (fits _)⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  unfold area conjugate
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => val i

lemma side_conj (lam : Fin b → ℕ) (mono : Antitone lam) (fits : ∀ i, lam i ≤ d) :
    side (conjugate d lam) = side lam := by
  have hi {i : Fin b} (h : i ∈ univ.filter fun j => j.val+1 ≤ lam j) : i.val < d :=
    lt_of_lt_of_le (mem_filter.mp h).2 (fits i)
  rw [side_formula,side_formula]
  symm
  apply card_bij (fun i h => (⟨i.val,hi h⟩ : Fin d))
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _,(box_iff lam mono i ⟨i.val,hi h⟩).mp (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ e => Fin.ext (congrArg (@Fin.val d) e)
  · intro j hj
    have q : j.val < conjugate d lam j := (mem_filter.mp hj).2
    have bound : conjugate d lam j ≤ b := by
      unfold conjugate
      exact (card_le_univ _).trans (Fintype.card_fin b).le
    let i : Fin b := ⟨j.val,lt_of_lt_of_le q bound⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(box_iff lam mono i j).mpr q⟩,Fin.ext rfl⟩

/-- The width filter counts paths by the columns to which boxes are
   appended. The first m columns of the original are exactly the
   first m rows of its conjugate. -/
def cWidth (d m : ℕ) (lam : Fin b → ℕ) := cRow m (conjugate d lam)

theorem durfee_width (lam : Fin b → ℕ) (mono : Antitone lam) (fits : ∀ i, lam i ≤ d)
    {m : ℕ} (hm : m ≤ d) (nz : cWidth d m lam ≠ 0) :
    side lam * (m + side lam) ≤ area lam := by
  have t := durfee_paths _ (conjugate_mono d lam) hm nz
  rwa [area_conj lam fits,side_conj lam mono fits] at t

end PriorCheck.Walk
#print axioms PriorCheck.Walk.durfee_width
