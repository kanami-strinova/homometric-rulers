import Marginals
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

/-- Swapping a map coordinate with an auxiliary value is an involution. -/
def coordinate (i : Fin n) (p : (Fin n → V) × V) : (Fin n → V) × V :=
  (Function.update p.1 i p.2, p.1 i)

omit [Fintype V] [DecidableEq V] in
lemma coord_invol (i : Fin n) : Function.Involutive (coordinate (V:=V) i) := by
  rintro ⟨f,x⟩
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j; simp [coordinate]
    · simp [coordinate,h]
  · simp [coordinate]

omit [DecidableEq V] in
lemma update_sum (Z : (Fin n → V) → ℤ) (i : Fin n) :
    (∑ f, ∑ x, Z (Function.update f i x)) = (Fintype.card V:ℤ) * ∑ f, Z f := by
  let p : ((Fin n → V) × V) ≃ ((Fin n → V) × V) :=
    ⟨coordinate i,coordinate i,coord_invol i,coord_invol i⟩
  calc
    _ = ∑ y : (Fin n → V) × V, Z (coordinate i y).1 := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ y : (Fin n → V) × V, Z y.1 :=
      Fintype.sum_equiv p _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul,mul_sum]

def cell (A : Pattern n) (W : V → V → ℤ) (f : Fin n → V) (u v : Fin n) :=
  if upper u v then W (f u) (f v) ^ A u v else 1
def removed (A : Pattern n) (W : V → V → ℤ) (f : Fin n → V) (i : Fin n) :=
  ∏ u ∈ univ.erase i, ∏ v ∈ univ.erase i, cell A W f u v

lemma isolate (C : Fin n → Fin n → ℤ) (i : Fin n) (h : C i i = 1) :
    (∏ u, ∏ v, C u v) =
      (∏ u ∈ univ.erase i, C i u * C u i) *
      (∏ u ∈ univ.erase i, ∏ v ∈ univ.erase i, C u v) := by
  have e (u : Fin n) : (∏ v, C u v) = C u i * ∏ v ∈ univ.erase i, C u v :=
    (mul_prod_erase _ (C u) (mem_univ i)).symm
  rw [←mul_prod_erase univ (fun u => ∏ v, C u v) (mem_univ i),e i,h,one_mul]
  rw [prod_congr (s₁ := univ.erase i) rfl (fun u _ => e u),prod_mul_distrib,
    ← mul_assoc,←prod_mul_distrib]

omit [Fintype V] [DecidableEq V] in
lemma row_cell (sa : Simple A) (s : SignMatrix W) (i j : Fin n) (ne : j ≠ i)
    (f : Fin n → V) (x : V) :
    cell A W (Function.update f i x) i j * cell A W (Function.update f i x) j i =
      if i ≠ j ∧ A i j = 1 then W x (f j) else 1 := by
  have h : A i j = 0 ∨ A i j = 1 := by have := sa.2.2 i j;omega
  rcases lt_or_gt_of_ne ne with e|e <;> rcases h with eq|eq <;>
    simp [cell,upper,e,not_lt.mpr e.le,ne,ne.symm,sa.1 j i,eq,s.sym (f j) x]

omit [Fintype V] [DecidableEq V] in
lemma remove_update (A : Pattern n) (W : V → V → ℤ) (f : Fin n → V) (i : Fin n) (x : V) :
    removed A W (Function.update f i x) i = removed A W f i := by
  refine prod_congr rfl ?_
  intro u hu
  refine prod_congr rfl ?_
  intro v hv
  simp [cell,(mem_erase.mp hu).1,(mem_erase.mp hv).1]

omit [Fintype V] [DecidableEq V] in
lemma break_row (sa : Simple A) (s : SignMatrix W) (i : Fin n) (f : Fin n → V) (x : V) :
    term A W (Function.update f i x) =
      (∏ j ∈ neigh A i, W x (f j)) * removed A W f i := by
  let C := cell A W (Function.update f i x)
  change (∏ u, ∏ v, C u v) = _
  rw [isolate C i (by simp [C,cell,upper])]
  congr 1
  · rw [neigh,prod_filter,←mul_prod_erase univ
      (fun j => if i ≠ j ∧ A i j = 1 then W x (f j) else 1) (mem_univ i)]
    simp only [ne_eq,not_true_eq_false,false_and,if_false,one_mul]
    exact prod_congr rfl fun j hj => row_cell sa s i j (mem_erase.mp hj).1 f x
  · exact remove_update _ _ _ _ _

omit [Fintype V] [DecidableEq V] in
lemma remove_eq (A : Pattern n) (i : Fin n) (f g : Fin n → V)
    (e : sameExcept i W W' f g) : removed A W f i = removed A W' g i := by
  refine prod_congr rfl ?_
  intro u hu
  refine prod_congr rfl ?_
  intro v hv
  rw [cell,cell,(e u v (mem_erase.mp hu).1 (mem_erase.mp hv).1).2]

omit [DecidableEq V] in
lemma near_eq (mom : Moments W W') (i : Fin n) (h : (neigh A i).card ≤ 2)
    (f g : Fin n → V) (e : sameExcept i W W' f g) :
    (∑ x, ∏ j ∈ neigh A i, W x (f j)) = ∑ x, ∏ j ∈ neigh A i, W' x (g j) := by
  have away (z : Fin n) (hz : z ∈ neigh A i) : z ≠ i := (in_neigh.mp hz).1.symm
  have cases' : (neigh A i).card = 0 ∨ (neigh A i).card = 1 ∨ (neigh A i).card = 2 := by omega
  rcases cases' with h0|h1|h2
  · simp [card_eq_zero.mp h0]
  · obtain ⟨u,hu⟩ := card_eq_one.mp h1
    simpa [hu] using mom.1 (f u) (g u)
  · obtain ⟨u,v,ne,hv⟩ := card_eq_two.mp h2
    have p := e u v (away u (by simp [hv])) (away v (by simp [hv]))
    simpa [hv,ne] using mom.2 _ _ _ _ p.1 p.2

omit [DecidableEq V] in
/-- The low-degree obstruction to varying the unrestricted signed
    graph sum. The summation includes maps with repeated images. -/
theorem low_degree [Nonempty V] (sa : Simple A) (s : SignMatrix W) (s' : SignMatrix W')
    (mom : Moments W W') (m : Marginal n W W') (i : Fin n) (h : (neigh A i).card ≤ 2) :
    (∑ f, term A W f) = ∑ f, term A W' f := by
  have nz : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply mul_left_cancel₀ nz
  rw [←update_sum _ i,←update_sum _ i]
  apply m i
  intro f g e
  simp only [break_row sa s,break_row sa s',← sum_mul]
  rw [remove_eq _ i f g e,near_eq mom i h f g e]

end SRGAudit.Plant.Nec
#print axioms SRGAudit.Plant.Nec.low_degree
