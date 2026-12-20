import MainProfile
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

def Profile (n : ℕ) (W : J → V → V → ℤ) (z : J → ℤ) :=
  ∀ F : SignGraph n, (∑ j, z j * countType (W j) F) = 0

theorem pass_classes (h : Profile n W z)
    (X : J → Finset V → ℤ)
    (inv : ∀ j l, ∀ S ∈ subsets (Fin n) V, ∀ T ∈ subsets (Fin n) V,
      key (Fin n) (W j) S = key (Fin n) (W l) T → X j S = X l T) :
    (∑ j, z j * ∑ S ∈ subsets (Fin n) V, X j S) = 0 := by
  let U := subsets (Fin n) V
  let K := (univ ×ˢ U).image (fun p : J × Finset V => key (Fin n) (W p.1) p.2)
  have hm (j : J) : ∀ S ∈ U, key (Fin n) (W j) S ∈ K :=
    fun S hS => mem_image.mpr ⟨(j,S),mem_product.mpr ⟨mem_univ _,hS⟩,rfl⟩
  have aux (j : J) : (∑ S ∈ U, X j S) =
      ∑ F ∈ K, ∑ S ∈ U.filter (fun S => key (Fin n) (W j) S = F), X j S :=
    (sum_fiberwise_of_maps_to (hm j) (X j)).symm
  change (∑ j, z j * ∑ S ∈ U, X j S) = 0
  simp only [aux,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun F hf => ?_
  obtain ⟨⟨l,T⟩,ht,e⟩ := mem_image.mp hf
  rw [← zero_mul (X l T), ← h F, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_sum,mul_assoc]
  congr 1
  rw [countType,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun S hS => inv j l S (mem_filter.mp hS).1 T
    (mem_product.mp ht).2 ((mem_filter.mp hS).2.trans e.symm)

theorem pass_embeddings (h : Profile n W z)
    (X : J → (Fin n → V) → ℤ)
    (inv : ∀ j l f g, Function.Injective f → Function.Injective g →
      pullback (W j) f = pullback (W l) g → X j f = X l g) :
    (∑ j, z j * ∑ f ∈ embeddings (Fin n) V, X j f) = 0 := by
  have hm : ∀ f ∈ embeddings (Fin n) V, imageOf f ∈ subsets (Fin n) V :=
    fun _ h => mem_image_of_mem _ h
  have aux (j : J) := (sum_fiberwise_of_maps_to hm (X j)).symm
  simp only [aux]
  refine pass_classes h _ ?_
  intro j l S hS T hT e
  obtain ⟨f,g,fi,gi,rfl,rfl,same⟩ := (key_iff (W j) (W l) S T hS hT).mp e
  rw [← sum_labels f fi (X j), ← sum_labels g gi (X l)]
  refine sum_congr rfl fun a ha => ?_
  exact inv j l _ _ (fi.comp (mem_emb.mp ha)) (gi.comp (mem_emb.mp ha))
    (congrArg (fun R => pullback R a) same)

#print axioms pass_embeddings
end SRGAudit.Plant.Prefix
