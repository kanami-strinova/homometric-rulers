import Local
open Finset
noncomputable section
namespace SRGAudit.Avoidance
variable {L X : Type} [DecidableEq X]

/-- Recovery in a single exposed row. R is the set of tested neighbours
    other than the pivot y. The old pivot is determined by their sum. -/
lemma decode_row [AddCommGroup L] {r r' : X ≃ L}
    {y z z' : X} {R : Finset X} (hy : y ∉ R) (hz : z ∉ R) (hz' : z' ∉ R)
    (a : r y + ∑ x ∈ R, r x = 0) (b : r' y + ∑ x ∈ R, r' x = 0)
    (e : ∀ x, r (Equiv.swap y z x) = r' (Equiv.swap y z' x)) :
    z = z' ∧ r = r' := by
  have h : ∀ x ∈ R, r x = r' x := by
    intro x hx
    have h1 : x ≠ y := fun eq => hy (eq ▸ hx)
    have h2 : x ≠ z := fun eq => hz (eq ▸ hx)
    have h3 : x ≠ z' := fun eq => hz' (eq ▸ hx)
    simpa [Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h1 h3] using e x
  rw [sum_congr rfl h] at a
  have hy' : r y = r' y := add_right_cancel (a.trans b.symm)
  have same : z = z' := by
    apply (Equiv.swap y z').injective
    apply r'.injective
    rw [← e z, Equiv.swap_apply_right, Equiv.swap_apply_right, hy']
  subst z'
  refine ⟨rfl, Equiv.ext ?_⟩
  intro x
  simpa using e (Equiv.swap y z x)

variable {E Ω : Type} [DecidableEq E] [DecidableEq Ω]
variable {U : Finset Ω} {B : E → Finset Ω} {N : E → Finset E} {p : E → ℝ}

/-- A pure finite substitute for independence: each bad configuration has
    several distinguishable encodings preserving all far event indicators. -/
structure Repair (U : Finset Ω) (B : E → Finset Ω) (N : E → Finset E)
    (p : E → ℝ) (i : E) (W : Type) [Fintype W] where
  code : Ω × W → Ω
  budget : 1 ≤ p i * Fintype.card W
  inside : ∀ x ∈ U, x ∈ B i → ∀ w, code (x,w) ∈ U
  remote : ∀ x ∈ U, x ∈ B i → ∀ w j, j ∉ N i → code (x,w) ∈ B j → x ∈ B j
  decode : ∀ x ∈ U, x ∈ B i → ∀ y ∈ U, y ∈ B i → ∀ w v,
    code (x,w) = code (y,v) → (x,w) = (y,v)

omit [DecidableEq E] in
theorem repair_count (i : E) {W : Type} [Fintype W] (R : Repair U B N p i W)
    (S : Finset E) (far : ∀ j ∈ S, j ∉ N i) (pos : 0 ≤ p i) :
    mass (good U B S ∩ B i) ≤ p i * mass (good U B S) := by
  classical
  let T := good U B S
  let D := (T ∩ B i) ×ˢ (univ : Finset W)
  have hin : ∀ x ∈ D, R.code x ∈ T := by
    rintro ⟨x,w⟩ hw
    obtain ⟨hx,hb⟩ := mem_inter.mp (mem_product.mp hw).1
    obtain ⟨hu,hg⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨R.inside x hu hb w, fun j hj h =>
      hg j hj (R.remote x hu hb w j (far j hj) h)⟩
  have hbi : Set.InjOn R.code (↑D) := by
    rintro ⟨x,w⟩ hx ⟨y,v⟩ hy he
    obtain ⟨a,b⟩ := mem_inter.mp (mem_product.mp hx).1
    obtain ⟨c,d⟩ := mem_inter.mp (mem_product.mp hy).1
    exact R.decode x (mem_filter.mp a).1 b y (mem_filter.mp c).1 d w v he
  have aux : D.card ≤ T.card := by
    rw [← card_image_iff.mpr hbi]
    exact card_le_card (image_subset_iff.mpr hin)
  unfold D at aux
  rw [card_product,card_univ] at aux
  have hh : mass (T ∩ B i) * Fintype.card W ≤ mass T := by
    unfold mass; exact_mod_cast aux
  have h1 := mul_le_mul_of_nonneg_left hh pos
  have h2 := mul_le_mul_of_nonneg_left R.budget (nn (T ∩ B i))
  change mass (T ∩ B i) ≤ p i * mass T
  linarith

theorem avoid_by_repairs (hu : U.Nonempty) (W : E → Type) [∀ i, Fintype (W i)]
    (R : ∀ i, Repair U B N p i (W i)) (pos : ∀ i, 0 ≤ p i)
    (self : ∀ i, i ∈ N i) (cost : ∀ i, 4 * ∑ j ∈ N i, p j ≤ 1) (S : Finset E) :
    ∃ w ∈ U, ∀ i ∈ S, w ∉ B i := by
  have setup : Setup U B N p :=
    ⟨pos, self, cost, fun i S far => repair_count i (R i) S far (pos i)⟩
  obtain ⟨w,hw⟩ := avoid setup hu S
  exact ⟨w,mem_filter.mp hw⟩

end SRGAudit.Avoidance
