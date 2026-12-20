import ShortLow
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

variable (p : Placement r k m)
def tag (i : Index r k) := code p (parity (graph i) (p.g i))
def column (i : Index r k) (b : Switch m) := Walsh.char b (tag p i)

lemma marked (i : Index r k) (x : Fin (orderOf i)) :
    ∃ y, tag p i (p.g i x,p.g i y) = true := by
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (((good i).2 x).1))
  obtain ⟨ne,edge⟩ := in_neigh.mp hy
  refine ⟨y,decide_eq_true ?_⟩
  exact ⟨p.inside i x,(p.gi i).ne ne,(pull_parity _ (good i).1.2.2 _ (p.gi i) x y).trans edge⟩

theorem balanced (i : Index r k) : (∑ b, column p i b) = 0 := by
  have ne : tag p i ≠ fun _ => false := by
    obtain ⟨y,hy⟩ := marked p i ⟨0,positive i⟩
    intro h
    rw [h] at hy
    contradiction
  have trivial (b : Switch m) : Walsh.char b (fun _ => false) = 1 := by
    simp [Walsh.char,Walsh.sign]
  simpa only [column,trivial,mul_one,if_neg ne] using Walsh.ortho (tag p i) (fun _ => false)

lemma covered (i : Index r k) {A : Pattern n} {f : Fin n → X m}
    (hit : tag p i = code p (parity A f)) : univ.image (p.g i) ⊆ univ.image f := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy⟩ := marked p i x
  rw [hit] at hy
  have edge : parity A f (p.g i x) (p.g i y) = 1 := (of_decide_eq_true hy).2.2
  by_contra h
  rw [parity_zero _ _ _ _ h] at edge
  omega

lemma same_size (i : Index r k) {A : Pattern (orderOf i)} (sa : Simple A)
    {f : Fin (orderOf i) → X m} (hit : tag p i = code p (parity A f)) :
    (isos (graph i) A).Nonempty := by
  have sub := covered p i hit
  have low := card_le_card sub
  rw [card_image_of_injective _ (p.gi i)] at low
  have inj : Function.Injective f := by
    have h := card_image_iff.mp (le_antisymm card_image_le low)
    exact fun _ _ e => h (mem_univ _) (mem_univ _) e
  have sur (x) : ∃ y, f y = p.g i x := by
    obtain ⟨y,_,h⟩ := mem_image.mp (sub (mem_image_of_mem _ (mem_univ x)))
    exact ⟨y,h⟩
  choose e he using sur
  refine ⟨e,mem_isos.mpr ⟨fun x y h =>
    p.gi i ((he x).symm.trans ((congrArg f h).trans (he y))),?_⟩⟩
  intro x y
  by_cases h : x = y
  · subst y;rw [(good i).1.2.1,sa.2.1]
  have eq := congrFun hit (p.g i x,p.g i y)
  simp only [tag,code,p.inside i x,(p.gi i).ne h,true_and,
    pull_parity _ (good i).1.2.2 _ (p.gi i)] at eq
  rw [← he x,← he y,pull_parity _ sa.2.2 _ inj] at eq
  have iff : graph i x y = 1 ↔ A (e x) (e y) = 1 := by
    have hh : f (e x) ≠ f (e y) := by rw [he,he];exact (p.gi i).ne h
    have hyp := (congrArg (fun t => t = true) eq).to_iff
    simp only [decide_eq_true_eq] at hyp
    exact ⟨fun t => (hyp.mp ⟨hh,t⟩).2, fun t => (hyp.mpr ⟨hh,t⟩).2⟩
  have := (good i).1.2.2 x y
  have := sa.2.2 (e x) (e y)
  omega

/-- A prescribed nonconstant Walsh frequency forces at least the order of the
    planted graph. At that order it also forces the isomorphism class. -/
theorem gate {i j : Index r k} (hj : orderOf j ≤ orderOf i)
    {f : Fin (orderOf j) → X m} (hit : tag p i = code p (parity (graph j) f)) :
    i = j := by
  have low := card_le_card (covered p i hit)
  rw [card_image_of_injective _ (p.gi i),card_univ,Fintype.card_fin] at low
  have high : (univ.image f).card ≤ orderOf j := card_image_le.trans
    (by rw [card_univ,Fintype.card_fin])
  have eq := le_antisymm (low.trans high) hj
  obtain ⟨⟨a,ha⟩,u⟩ := i
  obtain ⟨⟨b,hb⟩,v⟩ := j
  change a+1 = b+1 at eq
  obtain rfl := Nat.succ.inj eq
  have iso : (isos (model u) (model v)).Nonempty :=
    same_size p ⟨⟨a,ha⟩,u⟩ (model_allowed v).1 hit
  have h := (orbit_eq (model_allowed u).1 (model_allowed v).1).mp iso
  rw [model_eq,model_eq] at h
  obtain rfl := Subtype.ext h
  rfl

def entry (j i : Index r k) : ℤ :=
  ∑ b, column p i b * ∑ f, Nec.term (graph j) (host p b) f

theorem off (j i : Index r k) (hj : orderOf j ≤ orderOf i) (ne : i ≠ j) :
    entry p j i = 0 := by
  unfold entry column
  rw [transform p (good j).1,mul_eq_zero]
  right
  refine sum_eq_zero ?_
  intro f _
  exact if_neg (fun e => ne (gate p hj e.2))

theorem diag (i : Index r k) : 0 < entry p i i := by
  unfold entry column
  rw [transform p (good i).1]
  apply mul_pos
  · have pos : 0 < Fintype.card (X m) := Fintype.card_pos
    positivity
  · refine sum_pos' ?_ ⟨p.g i,mem_univ _,?_⟩
    · intro f _
      split <;> positivity
    · rw [if_pos ⟨planted_valid p i,rfl⟩]
      positivity

#print axioms off
#print axioms diag
#print axioms gate
#print axioms balanced
end SRGAudit.Plant.Short
