import Multiplicities
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- All unlabelled types on n vertices, indexed by their canonical sign matrices. -/
def graphs (n : ℕ) : Finset (SignGraph n) :=
  (univ.image (@decode n)).filter (fun F => SignMatrix F ∧ key (Fin n) F univ = F)

theorem graph_mem (F : SignGraph n) :
    F ∈ graphs n ↔ SignMatrix F ∧ key (Fin n) F univ = F := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  intro h
  exact mem_filter.mpr ⟨mem_image.mpr ⟨code F id,mem_univ _,recover h.1 id⟩,h⟩

lemma canonical_pullback (W : V → V → ℤ) (g : Fin n → V) (hg : Function.Injective g) :
    key (Fin n) (pullback W g) univ = key (Fin n) W (imageOf g) := by
  have hi : imageOf (@id (Fin n)) = univ := by simp [imageOf]
  rw [← hi,key,key,labels_reindex _ id Function.injective_id, labels_reindex W g hg]
  rfl

theorem key_mem {W : V → V → ℤ} (h : SignMatrix W) (S : Finset V)
    (hs : S ∈ subsets (Fin n) V) : key (Fin n) W S ∈ graphs n := by
  obtain ⟨g,gi,rfl,hg⟩ := key_witness W S hs
  rw [graph_mem, ← hg]
  exact ⟨⟨fun i => h.diag (g i),fun i j => h.sym (g i) (g j),
    fun i j => h.unit (g i) (g j)⟩,(canonical_pullback W g gi).trans hg.symm⟩

theorem no_other_types {W : V → V → ℤ} (h : SignMatrix W) {F : SignGraph n}
    (no : F ∉ graphs n) : countType W F = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro S hs
  obtain ⟨mem,eq⟩ := mem_filter.mp hs
  exact no (eq ▸ key_mem h S mem)

theorem every_type (F : SignGraph n) (h : F ∈ graphs n) :
    countType F F = 1 := by
  rw [full_order_count,if_pos ((graph_mem F).mp h).2]

omit [Fintype V] [DecidableEq V] in
theorem sign_encoding {W : V → V → ℤ} (h : SignMatrix W) (i j : V) :
    W i j = 1 - 2 * adj W i j := by
  rcases Bridge.values h i j with t|t <;> simp [adj,t]

/-- The signed coordinates c_A, over the complete index set of unlabelled graphs. -/
def coord (v : ↥(graphs n) → ℤ) (A : Pattern n) :=
  ∑ F : ↥(graphs n), v F * kernel upper A F.val

/-- All integer directions passing the connected-minimum-degree-three tests
    are realized on every sufficiently large power of two.  Here n denotes
    the pattern order k. The host order is (2^m)^2. -/
theorem all_directions (hn : 4 ≤ n) (v : ↥(graphs n) → ℤ)
    (vanish : ∀ A, Simple A → ¬ Core A → coord v A = 0) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ W W' : Points m → Points m → ℤ, regular W ∧ regular W' ∧
      (∀ k < n, ∀ F : SignGraph k, countType W F = countType W' F) ∧
      ∀ F : ↥(graphs n), (countType W F.val : ℤ) - countType W' F.val =
        2 * ((2:ℤ)^m)^n * v F := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨m₀,h⟩ := realize (fun F : ↥(graphs n) => F.val)
    (fun F => ((graph_mem _).mp F.property).1) (fun F => ((graph_mem _).mp F.property).2)
    v vanish
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨W,W',p,q,low,d⟩ := h m hm
  refine ⟨W,W',p,q,low,?_⟩
  intro F
  rw [d,sum_eq_single F]
  · simp
  · intro G _ ne
    exact if_neg (fun eq => ne (Subtype.ext eq))
  · simp

theorem order_points (m : ℕ) : Fintype.card (Points m) = (2^m)^2 := by
  rw [Fintype.card_prod, order,pow_two]

theorem hist_expansion {W : V → V → ℤ} (h : SignMatrix W) (A : Pattern n) :
    histogram upper A W = ∑ F ∈ graphs n, (countType W F:ℤ) * kernel upper A F := by
  have sub : seen (Fin n) W ⊆ graphs n := by
    intro i hi
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    exact key_mem h S hs
  apply sum_subset sub
  intro F _ missing
  have zero : countType W F = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro S hs
    obtain ⟨mem,eq⟩ := mem_filter.mp hs
    exact missing (mem_image.mpr ⟨S,mem,eq⟩)
  rw [zero,Nat.cast_zero,zero_mul]

theorem independent_counts (hn : 4 ≤ n) {m : ℕ}
    (big : threshold ((types n).card*n) n ≤ m) :
    ∃ W : List ↥(types n) → Points m → Points m → ℤ, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ k < n, ∀ F : SignGraph k, countType (W []) F = countType (W [j]) F) ∧
      ∀ z : ↥(types n) → ℤ, (∀ F ∈ graphs n, (∑ j, z j *
          ((countType (W []) F:ℤ) - countType (W [j]) F)) = 0) → ∀ j, z j = 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨W,p,h,_,ind⟩ := complete_axes big
  refine ⟨W,p,h,?_⟩
  intro z rel
  apply ind
  intro i
  simp only [hist_expansion (p _).1,← sum_sub_distrib,← sub_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro F hF
  rw [← sum_mul,rel F hF,zero_mul]

#print axioms order_points
#print axioms independent_counts
#print axioms key_mem
#print axioms no_other_types
#print axioms every_type
#print axioms sign_encoding
#print axioms all_directions
end SRGAudit.Plant
