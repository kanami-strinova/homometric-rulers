import OrbitBridge
open Finset Classical
noncomputable section
namespace SRGAudit.Bridge
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def undirected (U : V → V → ℤ) (x y : V) := U x y * U y x
def pullback (W : V → V → ℤ) (f : I → V) (i j : I) := W (f i) (f j)

/-- The set of all labellings of a given induced subgraph on S. -/
def labelSet (I : Type) [Fintype I] [DecidableEq I] (W : V → V → ℤ) (S : Finset V) :=
  ((embeddings I V).filter (fun f => imageOf f = S)).image (pullback W)

/-- A canonical representative depends only on the set of labellings. -/
def pick (R : Finset (I → I → ℤ)) : I → I → ℤ :=
  if h : R.Nonempty then h.choose else fun _ _ => 0

def key (I : Type) [Fintype I] [DecidableEq I] (W : V → V → ℤ) (S : Finset V) :=
  pick (labelSet I W S)

def countType (W : V → V → ℤ) (F : I → I → ℤ) :=
  ((subsets I V).filter (fun S => key I W S = F)).card

def seen (I : Type) [Fintype I] [DecidableEq I] (W : V → V → ℤ) :=
  (subsets I V).image (key I W)

def kernel (O : I → I → Bool) (A : I → I → ℕ) (F : I → I → ℤ) :=
  ∑ C ∈ copiesOf A, ∏ i, ∏ j, if O i j then (F i j)^C i j else 1

def histogram (O : I → I → Bool) (A : I → I → ℕ) (W : V → V → ℤ) :=
  ∑ F ∈ seen I W, (countType W F:ℤ) * kernel O A F

lemma key_witness (W : V → V → ℤ) (S : Finset V) (hs : S ∈ subsets I V) :
    ∃ f : I → V, Function.Injective f ∧ imageOf f = S ∧ pullback W f = key I W S := by
  have h : (labelSet I W S).Nonempty := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
    exact ⟨pullback W f,mem_image_of_mem _ (mem_filter.mpr ⟨hf,rfl⟩)⟩
  have a : key I W S ∈ labelSet I W S := by
    rw [key,pick,dif_pos h]
    exact h.choose_spec
  obtain ⟨f,hf,eq⟩ := mem_image.mp a
  exact ⟨f,mem_emb.mp (mem_filter.mp hf).1,(mem_filter.mp hf).2,eq⟩

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
lemma factor_one (U : V → V → ℤ) (g : I → V) (O : I → I → Bool)
    (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0) :
    (∏ i, ∏ j, if O i j then (pullback (undirected U) g i j)^A i j else 1) =
      contribution A U g := by
  let D := fun i j => (U (g i) (g j)) ^ A i j
  have factor (i j : I) :
      (pullback (undirected U) g i j) ^ A i j = D i j * D j i := by
    simp only [pullback,undirected,D, ← sym i j, mul_pow]
  let P := fun i j => if O i j then D i j else 1
  let Q := fun i j => if O j i then D i j else 1
  have one (i j : I) : (if O i j then D i j * D j i else 1) = P i j * Q j i := by
    unfold P Q
    split <;> simp
  have two (i j : I) : P i j * Q i j = D i j := by
    by_cases h : i = j
    · subst j
      simp [P,Q,D,loop]
    · have ht := orientation i j h
      unfold P Q
      revert ht
      cases O i j <;> cases O j i <;> simp
  simp only [factor, one, prod_mul_distrib]
  rw [prod_comm (f := fun i j => Q j i), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => two i j

omit [Fintype V] [DecidableEq V] in
theorem evaluate_kernel (U : V → V → ℤ) (g : I → V) (O : I → I → Bool)
    (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) :
    kernel O A (pullback (undirected U) g) = orbitValue A U g := by
  refine sum_congr rfl ?_
  intro C hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  have pi := mem_emb.mp hp
  apply factor_one U g O orientation _ (parity_symm A sym p)
  intro i
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective pi i
  rw [pull_parity A small p pi,loop]

theorem histogram_eq (U : V → V → ℤ) (O : I → I → Bool)
    (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) :
    histogram O A (undirected U) = coordinate A U := by
  let W := undirected U
  have hm : ∀ S ∈ subsets I V, key I W S ∈ seen I W := fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ S ∈ subsets I V, kernel O A (key I W S) := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_congr rfl ?_
      intro F _
      rw [countType, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S h => by rw [(mem_filter.mp h).2]
    _ = _ := by
      refine sum_congr rfl ?_
      intro S hs
      obtain ⟨f,fi,eq,ke⟩ := key_witness W S hs
      have h : ∃ g : I → V, Function.Injective g ∧ imageOf g = S := ⟨f,fi,eq⟩
      rw [dif_pos h, ←ke, evaluate_kernel U f O orientation A sym loop small]
      exact invariant A U small f h.choose fi h.choose_spec.1 (eq.trans h.choose_spec.2.symm)

theorem signed_histogram (U : V → V → ℤ) (O : I → I → Bool)
    (orientation : ∀ i j, i ≠ j → O i j ≠ O j i)
    (A : I → I → ℕ) (sym : ∀ i j, A i j = A j i) (loop : ∀ i, A i i = 0)
    (small : ∀ i j, A i j < 2) :
    signed A U = aut A * histogram O A (undirected U) := by
  rw [histogram_eq U O orientation A sym loop small,coordinate_formula A U small]

end SRGAudit.Bridge
