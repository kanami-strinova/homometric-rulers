import NormalizedSwitch
open Finset Classical
noncomputable section
namespace SRGAudit.Bridge

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def embeddings (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] : Finset (I → V) :=
  univ.filter Function.Injective

def imageOf (f : I → V) := univ.image f

def subsets (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] :=
  (embeddings I V).image imageOf

def copiesOf (A : I → I → ℕ) := (embeddings I I).image (parity A)

/-- U x y and U y x multiply to W x y. -/
def contribution (A : I → I → ℕ) (U : V → V → ℤ) (f : I → V) :=
  ∏ i, ∏ j, (U (f i) (f j))^A i j

def signed (A : I → I → ℕ) (U : V → V → ℤ) :=
  ∑ f ∈ embeddings I V, contribution A U f

def orbitValue (A : I → I → ℕ) (U : V → V → ℤ) (f : I → V) :=
  ∑ C ∈ copiesOf A, contribution C U f

omit [DecidableEq V] in
lemma mem_emb {f : I → V} : f ∈ embeddings I V ↔ Function.Injective f := by
  simp [embeddings]

omit [DecidableEq V] [Fintype V] in
lemma orbit_reindex (A : I → I → ℕ) (U : V → V → ℤ)
    (small : ∀ i j, A i j < 2) (g : I → V) (e : I → I) (hi : Function.Injective e) :
    contribution A U (g ∘ e) = contribution (parity A e) U g := by
  let p := Equiv.ofBijective e ⟨hi, Finite.surjective_of_injective hi⟩
  refine Fintype.prod_equiv p _ _ ?_
  intro i
  refine Fintype.prod_equiv p _ _ ?_
  intro j
  change U (g (e i)) (g (e j)) ^ A i j = U (g (e i)) (g (e j)) ^ parity A e (e i) (e j)
  rw [pull_parity A small e hi]

lemma multiply_orbit (A : I → I → ℕ) (C : I → I → ℕ)
    (small : ∀ i j, A i j < 2) (hc : C ∈ copiesOf A) :
    ((embeddings I I).filter (fun e => parity A e = C)).card = aut A := by
  have same : (embeddings I I).filter (fun e => parity A e = C) = isos A C := by
    ext e
    rw [mem_filter,mem_emb,mem_isos]
    constructor
    · rintro ⟨he,hh⟩
      exact ⟨he,entry_iff e he small hh⟩
    · rintro ⟨he,hh⟩
      refine ⟨he, ?_⟩
      funext x y
      obtain ⟨i,rfl⟩ := Finite.surjective_of_injective he x
      obtain ⟨j,rfl⟩ := Finite.surjective_of_injective he y
      rw [pull_parity A small e he, hh]
  rw [same]
  apply iso_aut
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  exact ⟨e,mem_isos.mpr ⟨mem_emb.mp he, fun i j => (pull_parity A small e (mem_emb.mp he) i j).symm⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem perm_sum (A : I → I → ℕ) (U : V → V → ℤ) (small : ∀ i j, A i j < 2)
    (g : I → V) :
    (∑ e ∈ embeddings I I, contribution A U (g ∘ e)) = (aut A:ℤ) * orbitValue A U g := by
  have hm : ∀ e ∈ embeddings I I, parity A e ∈ copiesOf A :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm,orbitValue,mul_sum]
  refine sum_congr rfl ?_
  intro C hc
  calc
    _ = ∑ _e ∈ (embeddings I I).filter (fun e => parity A e = C), contribution C U g := by
      refine sum_congr rfl ?_
      intro e he
      obtain ⟨h,eq⟩ := mem_filter.mp he
      rw [orbit_reindex A U small g e (mem_emb.mp h),eq]
    _ = _ := by rw [sum_const,multiply_orbit A C small hc,nsmul_eq_mul]

lemma sum_labels (g : I → V) (gi : Function.Injective g) (F : (I → V) → ℤ) :
    (∑ e ∈ embeddings I I, F (g ∘ e)) =
      ∑ f ∈ (embeddings I V).filter (fun f => imageOf f = imageOf g), F f := by
  refine sum_bij (fun e _ => g ∘ e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    have ei := mem_emb.mp he
    refine mem_filter.mpr ⟨mem_emb.mpr (gi.comp ei), ?_⟩
    ext v
    simp only [imageOf, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨e i,hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j,rfl⟩ := Finite.surjective_of_injective ei i
      exact ⟨j,hi⟩
  · intro e _ d _ h
    exact funext fun i => gi (congrFun h i)
  · intro f hf
    obtain ⟨h,eq⟩ := mem_filter.mp hf
    have cover (i : I) : ∃ j, g j = f i := by
      have t : f i ∈ imageOf g := eq ▸ (show f i ∈ imageOf f from mem_image_of_mem f (mem_univ i))
      simpa [imageOf] using t
    let e := fun i => (cover i).choose
    have ge : g ∘ e = f := funext fun i => (cover i).choose_spec
    exact ⟨e,mem_emb.mpr (Function.Injective.of_comp (ge.symm ▸ mem_emb.mp h)), ge⟩

theorem subset_formula (A : I → I → ℕ) (U : V → V → ℤ)
    (small : ∀ i j, A i j < 2) (g : I → V) (gi : Function.Injective g) :
    (∑ f ∈ (embeddings I V).filter (fun f => imageOf f = imageOf g), contribution A U f) =
    aut A * orbitValue A U g :=
  (sum_labels g gi (contribution A U)).symm.trans (perm_sum A U small g)

theorem invariant (A : I → I → ℕ) (U : V → V → ℤ)
    (small : ∀ i j, A i j < 2) (g f : I → V) (gi : Function.Injective g)
    (fi : Function.Injective f) (same : imageOf g = imageOf f) :
    orbitValue A U g = orbitValue A U f := by
  apply mul_left_cancel₀ (show (aut A:ℤ) ≠ 0 by exact_mod_cast (aut_pos A).ne')
  rw [←subset_formula A U small g gi, ←subset_formula A U small f fi,same]

def coordinate (A : I → I → ℕ) (U : V → V → ℤ) :=
  ∑ S ∈ subsets I V, if h : ∃ f : I → V, Function.Injective f ∧ imageOf f = S
    then orbitValue A U h.choose else 0

theorem coordinate_formula (A : I → I → ℕ) (U : V → V → ℤ)
    (small : ∀ i j, A i j < 2) :
    signed A U = aut A * coordinate A U := by
  have hm : ∀ e ∈ embeddings I V, imageOf e ∈ subsets I V :=
    fun _ h => mem_image_of_mem _ h
  rw [signed,← sum_fiberwise_of_maps_to hm,coordinate,mul_sum]
  refine sum_congr rfl ?_
  intro S hs
  have h : ∃ f : I → V, Function.Injective f ∧ imageOf f = S := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hs
    exact ⟨g, mem_emb.mp hg, rfl⟩
  rw [dif_pos h]
  exact (congrArg (fun R => ∑ f ∈ (embeddings I V).filter (fun f => imageOf f = R),
    contribution A U f) h.choose_spec.2.symm).trans (subset_formula A U small _ h.choose_spec.1)

end SRGAudit.Bridge


