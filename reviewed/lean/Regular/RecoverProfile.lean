import GraphCounts
import Walsh
open Finset Classical
noncomputable section
namespace SRGAudit.Bridge
variable {n : ℕ} {V X L : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype L]

def upper (i j : Fin n) : Bool := decide (i < j)
def graphOf (b : Fin n × Fin n → Bool) (i j : Fin n) : ℕ :=
  if i < j then (b (i,j)).toNat else if j < i then (b (j,i)).toNat else 0

theorem graph_props (b : Fin n × Fin n → Bool) :
    (∀ i j, graphOf b i j = graphOf b j i) ∧
    (∀ i, graphOf b i i = 0) ∧ (∀ i j, graphOf b i j < 2) := by
  refine ⟨?_,by simp [graphOf],?_⟩
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · simp [graphOf,h,not_lt.mpr h.le]
    · rw [h]
    · simp [graphOf,h,not_lt.mpr h.le]
  · intro i j
    have f (a : Bool) : a.toNat < 2 := by cases a <;> decide
    unfold graphOf
    split_ifs <;> first | exact f _ | decide

lemma orient (i j : Fin n) (h : i ≠ j) : upper i j ≠ upper j i := by
  rcases lt_or_gt_of_ne h with e|e <;> simp [upper,e,not_lt.mpr e.le]

def code (W : V → V → ℤ) (f : Fin n → V) (p : Fin n × Fin n) :=
  if p.1 < p.2 then decide (W (f p.1) (f p.2) = -1) else false

def decode (c : Fin n × Fin n → Bool) (i j : Fin n) : ℤ :=
  if graphOf c i j = 1 then -1 else 1

def labelled (W : V → V → ℤ) (c : Fin n × Fin n → Bool) : ℤ :=
  ∑ f ∈ embeddings (Fin n) V, if code W f = c then 1 else 0

structure SignMatrix (W : V → V → ℤ) : Prop where
  diag : ∀ x, W x x = 1
  sym : ∀ x y, W x y = W y x
  unit : ∀ x y, W x y * W x y = 1

omit [Fintype V] [DecidableEq V] in
lemma values {W : V → V → ℤ} (h : SignMatrix W) (x y : V) :
    W x y = -1 ∨ W x y = 1 := by
  have p : (W x y + 1) * (W x y - 1) = 0 := by linarith [h.unit x y]
  rcases mul_eq_zero.mp p with p|p <;> omega

omit [Fintype V] [DecidableEq V] in
lemma recover {W : V → V → ℤ} (h : SignMatrix W) (f : Fin n → V) :
    decode (code W f) = pullback W f := by
  funext i j
  rcases lt_trichotomy i j with e|e|e
  · rcases values h (f i) (f j) with t|t <;> simp [decode,code,graphOf,pullback,e,t]
  · subst j; simp [decode,graphOf,pullback,h.diag]
  · rcases values h (f j) (f i) with t|t <;>
      simp [decode,code,graphOf,pullback,e,t,not_lt.mpr e.le,h.sym (f i) (f j)]

theorem walsh_label {W : X × L → X × L → ℤ} (h : SignMatrix W)
    (b : Fin n × Fin n → Bool) :
    Walsh.tr (labelled W) b = edgeSum upper (graphOf b) W := by
  unfold Walsh.tr labelled
  simp only [sum_mul]
  rw [sum_comm]
  have aux (f : Fin n → X × L) :
      (∑ c, (if code W f = c then (1:ℤ) else 0) * Walsh.char b c) =
      ∏ i, ∏ j, if upper i j then W (f i) (f j) ^ graphOf b i j else 1 := by
    simp only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,Walsh.char,Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases e : i < j
    · rcases values h (f i) (f j) with t|t <;>
        cases p : b (i,j) <;> simp [Walsh.sign,code,e,t,graphOf,upper,p]
    · simp [Walsh.sign,code,e,upper]
  simp only [aux]
  rw [embeddings,sum_filter]
  let p := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => L)
  let H := fun t : (Fin n → X) × (Fin n → L) => if separated t.1 t.2 then
      ∏ i, ∏ j, if upper i j then W (t.1 i,t.2 i) (t.1 j,t.2 j)^graphOf b i j else 1 else 0
  calc
    _ = ∑ t, H t := by
      rw [← Equiv.sum_comp p H]
      refine sum_congr rfl fun f _ => ?_
      unfold H
      by_cases h' : Function.Injective f
      · rw [if_pos h',if_pos (show separated (p f).1 (p f).2 from h')];rfl
      · rw [if_neg h',if_neg (show ¬separated (p f).1 (p f).2 from h')]
    _ = _ := by rw [Fintype.sum_prod_type];rfl

def canonical (c : Fin n × Fin n → Bool) :=
  pick ((embeddings (Fin n) (Fin n)).image (pullback (decode c)))

theorem canonical_counts {W : V → V → ℤ} (h : SignMatrix W)
    (F : Fin n → Fin n → ℤ) :
    (∑ c : Fin n × Fin n → Bool, labelled W c * (if canonical c = F then 1 else 0)) =
    (countType W F : ℤ) * (embeddings (Fin n) (Fin n)).card := by
  have hm : ∀ f ∈ embeddings (Fin n) V, imageOf f ∈ subsets (Fin n) V :=
    fun _ hf => mem_image_of_mem _ hf
  unfold labelled
  simp only [sum_mul]
  rw [sum_comm]
  simp only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  rw [← sum_fiberwise_of_maps_to hm,countType,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl ?_
  intro S hs
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hs
  have eq := sum_labels g (mem_emb.mp hg)
    (fun f => if canonical (code W f) = F then (1:ℤ) else 0)
  rw [← eq]
  have keyeq (e : Fin n → Fin n) (he : e ∈ embeddings (Fin n) (Fin n)) :
      canonical (code W (g ∘ e)) = key (Fin n) W (imageOf g) := by
    rw [canonical,recover h,← labels_reindex W _ ((mem_emb.mp hg).comp (mem_emb.mp he))]
    have same : imageOf (g ∘ e) = imageOf g :=
      (mem_filter.mp (show g ∘ e ∈ (embeddings (Fin n) V).filter
        (fun f => imageOf f = imageOf g) from mem_filter.mpr
        ⟨mem_emb.mpr ((mem_emb.mp hg).comp (mem_emb.mp he)), by
          ext v
          simp only [imageOf,mem_image,mem_univ,Function.comp_apply,true_and]
          exact ⟨fun ⟨i,p⟩ => ⟨e i,p⟩, fun ⟨i,p⟩ => by
            obtain ⟨j,rfl⟩ := Finite.surjective_of_injective (mem_emb.mp he) i
            exact ⟨j,p⟩⟩⟩)).2
    rw [same];rfl
  rw [sum_congr rfl (f := fun e => if canonical (code W (g ∘ e)) = F then (1:ℤ) else 0)
    (g := fun _ => if key (Fin n) W (imageOf g) = F then 1 else 0)
    (fun e he => by dsimp only;rw [keyeq e he]),sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero]

theorem lower_profile {W W' : X × L → X × L → ℤ}
    [DecidableEq X] [DecidableEq L] (hw : SignMatrix W) (hw' : SignMatrix W')
    (hs : ∀ b : Fin n × Fin n → Bool, edgeSum upper (graphOf b) W =
        edgeSum upper (graphOf b) W') (F : Fin n → Fin n → ℤ) :
    countType W F = countType W' F := by
  have z : @labelled n _ _ W = @labelled n _ _ W' := by
    apply Walsh.injective
    funext b
    rw [walsh_label hw,walsh_label hw',hs]
  have c := canonical_counts hw F
  rw [z,canonical_counts hw' F] at c
  have pos : 0 < (embeddings (Fin n) (Fin n)).card :=
    card_pos.mpr ⟨id,mem_emb.mpr Function.injective_id⟩
  have hn : ((embeddings (Fin n) (Fin n)).card : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
  exact_mod_cast (mul_right_cancel₀ hn c.symm)
#print axioms walsh_label
#print axioms canonical_counts
#print axioms lower_profile
end SRGAudit.Bridge
