import Realization
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {M V J : Type} [Fintype M] [Fintype J] [Fintype V] [DecidableEq V]
  {m n : ℕ}

theorem labelled_transform {W : V → V → ℤ} (h : SignMatrix W)
    (b : Fin n × Fin n → Bool) :
    Walsh.tr (labelled W) b = (aut (graphOf b):ℤ) * histogram upper (graphOf b) W := by
  let e := Fintype.equivFin V
  let U := fun x y => if e x < e y then W x y else 1
  have wu : undirected U = W := by
    funext x y
    rcases lt_trichotomy (e x) (e y) with hxy|hxy|hxy
    · simp [undirected,U,hxy,not_lt.mpr hxy.le]
    · have eq := e.injective hxy
      subst y; simp [undirected,U,h.diag]
    · simp [undirected,U,hxy,not_lt.mpr hxy.le,h.sym y x]
  obtain ⟨sym,loop,small⟩ := graph_props b
  have eq := signed_histogram U upper orient (graphOf b) sym loop small
  rw [wu] at eq
  rw [← eq,signed]
  unfold Walsh.tr labelled
  simp only [sum_mul]
  rw [sum_comm]
  have aux (f : Fin n → V) :
      (∑ c, (if code W f = c then (1:ℤ) else 0) * Walsh.char b c) =
      ∏ i, ∏ j, if upper i j then W (f i) (f j) ^ graphOf b i j else 1 := by
    simp only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,Walsh.char,Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases e : i < j
    · rcases Bridge.values h (f i) (f j) with t|t <;>
        cases p : b (i,j) <;> simp [Walsh.sign,code,e,t,graphOf,upper,p]
    · simp [Walsh.sign,code,e,upper]
  simp only [aux]
  refine sum_congr rfl fun f _ => ?_
  have a := factor_one U f upper orient _ sym loop
  rw [wu] at a
  exact a

theorem integral_direction [Nonempty (Fin n)] (C : M → Fin n → Fin n → ℕ)
    (core : ∀ i, Core (C i)) (big : threshold (Fintype.card M*n) n ≤ m)
    (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup)
    (G : J → Fin n → Fin n → ℤ) (sg : ∀ j, SignMatrix (G j)) (v : J → ℤ)
    (coef : ∀ A : Fin n → Fin n → ℕ, (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
          (∀ i j, A i j < 2) →
          ∑ j, v j * histogram upper A (G j) = isoBalance A C pos - isoBalance A C neg) :
    ∃ W W' : Points m → Points m → ℤ, regular W ∧ regular W' ∧
      (∀ k < n, ∀ F : Fin k → Fin k → ℤ, countType W F = countType W' F) ∧
      ∀ F : Fin n → Fin n → ℤ, (countType W F : ℤ) - countType W' F =
        2 * ((2:ℤ)^m)^n * ∑ j, v j * countType (G j) F := by
  obtain ⟨H,p,h⟩ := host_family C core big
  obtain ⟨low,eq⟩ := h neg pos hn hp
  refine ⟨H neg,H pos,p neg,p pos,low,?_⟩
  let t := 2 * ((2:ℤ)^m)^n
  let w := fun c : Fin n × Fin n → Bool => ∑ j, v j * labelled (G j) c
  have tr (b : Fin n × Fin n → Bool) :
      Walsh.tr w b = ∑ j, v j * Walsh.tr (labelled (G j)) b := by
    simp only [Walsh.tr,w,sum_mul,mul_assoc,mul_sum]
    rw [sum_comm]
  have z : (fun c : Fin n × Fin n → Bool => labelled (H neg) c - labelled (H pos) c)
      = fun c => t * w c := by
    apply Walsh.scale
    intro b
    have sub : Walsh.tr (fun c : Fin n × Fin n → Bool => labelled (H neg) c - labelled (H pos) c) b =
        Walsh.tr (labelled (H neg)) b - Walsh.tr (labelled (H pos)) b := by
      simp only [Walsh.tr,sub_mul,sum_sub_distrib]
    obtain ⟨sym,loop,small⟩ := graph_props b
    rw [sub,tr,labelled_transform (p neg).1,labelled_transform (p pos).1,← mul_sub,
      eq _ sym loop small,← coef _ sym loop small]
    simp only [labelled_transform (sg _),mul_sum]
    refine sum_congr rfl ?_
    intro j _
    unfold t
    ring
  intro F
  let g := fun c : Fin n × Fin n → Bool => if canonical c = F then (1:ℤ) else 0
  have h' := congrArg (fun u : (Fin n × Fin n → Bool) → ℤ => ∑ c, u c * g c) z
  dsimp only [g,w] at h'
  simp only [sub_mul,sum_sub_distrib,canonical_counts (p neg).1,canonical_counts (p pos).1,
    mul_assoc,← mul_sum] at h'
  let N := (embeddings (Fin n) (Fin n)).card
  have posN : 0 < N := card_pos.mpr ⟨id,mem_emb.mpr Function.injective_id⟩
  apply mul_right_cancel₀ (show (N:ℤ) ≠ 0 by exact_mod_cast posN.ne')
  rw [sub_mul,h',mul_assoc _ (∑ _, _) (N : ℤ)]
  congr 1
  rw [sum_mul]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← mul_sum,canonical_counts (sg j)]

lemma full_order : subsets (Fin n) (Fin n) = {univ} := by
  ext S
  rw [mem_singleton]
  constructor
  · intro hs
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
    ext i
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective (mem_emb.mp hf) i
    exact iff_of_true (mem_image.mpr ⟨j,mem_univ _,hj⟩) (mem_univ _)
  · rintro rfl
    exact mem_image.mpr ⟨id,mem_emb.mpr Function.injective_id,by simp [imageOf]⟩

lemma full_order_count (G F : Fin n → Fin n → ℤ) :
    countType G F = if key (Fin n) G univ = F then 1 else 0 := by
  rw [countType,full_order]
  by_cases h : key (Fin n) G univ = F
  · rw [filter_singleton,if_pos h,if_pos h,card_singleton]
  · rw [filter_singleton,if_neg h,if_neg h,card_empty]

lemma full_order_histogram (G : Fin n → Fin n → ℤ) (A : Fin n → Fin n → ℕ) :
    histogram upper A G = kernel upper A (key (Fin n) G univ) := by
  simp [histogram,seen,full_order,full_order_count]

/-- Integral realization for canonical signed types.  The pattern list gives
    the signed multiplicity table for the desired kernel coordinates. -/
theorem canonical_direction [Nonempty (Fin n)] (C : M → Fin n → Fin n → ℕ)
    (core : ∀ i, Core (C i)) (big : threshold (Fintype.card M*n) n ≤ m)
    (neg pos : List M) (hn : neg.Nodup) (hp : pos.Nodup)
    (G : J → Fin n → Fin n → ℤ) (sg : ∀ j, SignMatrix (G j))
    (kg : ∀ j, key (Fin n) (G j) univ = G j) (v : J → ℤ)
    (coef : ∀ A : Fin n → Fin n → ℕ, (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
          (∀ i j, A i j < 2) →
          ∑ j, v j * kernel upper A (G j) = isoBalance A C pos - isoBalance A C neg) :
    ∃ W W' : Points m → Points m → ℤ, regular W ∧ regular W' ∧
      (∀ k < n, ∀ F : Fin k → Fin k → ℤ, countType W F = countType W' F) ∧
      ∀ F : Fin n → Fin n → ℤ, (countType W F : ℤ) - countType W' F =
        2 * ((2:ℤ)^m)^n * ∑ j, if G j = F then v j else 0 := by
  obtain ⟨W,W',a,b,h,e⟩ := integral_direction C core big neg pos hn hp G sg v
    (fun A p q r => by simpa only [full_order_histogram,kg] using coef A p q r)
  refine ⟨W,W',a,b,h,?_⟩
  intro F
  simpa only [full_order_count,kg,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,
    mul_one,mul_zero] using e F

#print axioms canonical_direction
#print axioms labelled_transform
#print axioms integral_direction
end SRGAudit.Plant
