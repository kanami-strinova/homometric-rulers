import ColumnProduct
open Finset Classical
noncomputable section
namespace PriorCheck.Branch

variable {U V I J : Type} {b n : ℕ}

abbrev Action (U J : Type) := U → U → Equiv.Perm J

/-- Each summand may use its own placement of slots. Column alternation
    is required within a placement, not for the sum across placements. -/
structure ColSum (sw : Action U J) (mu : Fin b → ℕ) (g : J → ℝ) where
  d : ℕ
  loc : Fin d → U ≃ Cell mu
  values : Fin d → J → ℝ
  expand : ∀ x, g x = ∑ r, values r x
  antisym : ∀ r u v, u ≠ v → col mu (loc r u) = col mu (loc r v) →
    ∀ j, values r (sw u v j) = - values r j

/-- Only row swaps internal to one of the two slot groups are used. -/
structure RowSum (sw : Action U J) (tw : Action V I) (xi : Fin b → ℕ)
    (f : I → J → ℝ) where
  d : ℕ
  loc : Fin d → U ⊕ V ≃ Cell xi
  values : Fin d → I → J → ℝ
  expand : ∀ x y, f x y = ∑ r, values r x y
  symL : ∀ r u v, row xi (loc r (.inl u)) = row xi (loc r (.inl v)) →
    ∀ i j, values r i (sw u v j) = values r i j
  symR : ∀ r u v, row xi (loc r (.inr u)) = row xi (loc r (.inr v)) →
    ∀ i j, values r (tw u v i) j = values r i j

variable [Fintype I] [Fintype J] {sw : Action U J} {tw : Action V I}
  {f : I → J → ℝ} {g : J → ℝ} {h : I → ℝ} {mu nu xi : Fin b → ℕ}

def overlap (f : I → J → ℝ) (g : J → ℝ) (h : I → ℝ) :=
  ∑ i, ∑ j, f i j * g j * h i

lemma cross_left (p : Equiv.Perm J)
    (fp : ∀ i j, f i (p j) = f i j) (gp : ∀ j, g (p j) = -g j) :
    overlap f g h = 0 := by
  apply sum_eq_zero
  intro i _
  have e := Fintype.sum_equiv p (fun j => -(f i j * g j * h i))
    (fun j => f i j * g j * h i) (fun j => by dsimp; rw [fp,gp];ring)
  rw [sum_neg_distrib] at e
  linarith

lemma cross_right (p : Equiv.Perm I)
    (fp : ∀ i j, f (p i) j = f i j) (hp : ∀ i, h (p i) = -h i) :
    overlap f g h = 0 := by
  unfold overlap
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have e := Fintype.sum_equiv p (fun i => -(f i j * g j * h i))
    (fun i => f i j * g j * h i) (fun i => by dsimp; rw [fp,hp];ring)
  rw [sum_neg_distrib] at e
  linarith

lemma pair_exists (F : RowSum sw tw xi f) (G : ColSum sw mu g) (H : ColSum tw nu h)
    (nz : overlap f g h ≠ 0) :
    ∃ r s t, overlap (F.values r) (G.values s) (H.values t) ≠ 0 := by
  have ef : overlap f g h = ∑ r, overlap (F.values r) g h := by
    unfold overlap
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun r i => ∑ j, F.values r i j * g j * h i)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun r j => F.values r i j * g j * h i)]
    simp only [F.expand,sum_mul]
  rw [ef] at nz
  obtain ⟨r,_,nz'⟩ := exists_ne_zero_of_sum_ne_zero nz
  let a := F.values r
  have eg : overlap a g h = ∑ s, overlap a (G.values s) h := by
    unfold overlap
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun s i => ∑ j, a i j * G.values s j * h i)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun s j => a i j * G.values s j * h i)]
    simp only [G.expand,mul_sum,sum_mul]
  change overlap a g h ≠ 0 at nz'
  rw [eg] at nz'
  obtain ⟨s,_,nz''⟩ := exists_ne_zero_of_sum_ne_zero nz'
  let c := G.values s
  have eh : overlap a c h = ∑ t, overlap a c (H.values t) := by
    unfold overlap
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun t i => ∑ j, a i j * c j * H.values t i)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun t j => a i j * c j * H.values t i)]
    simp only [H.expand,mul_sum]
  change overlap a c h ≠ 0 at nz''
  rw [eh] at nz''
  obtain ⟨t,_,nz'''⟩ := exists_ne_zero_of_sum_ne_zero nz''
  exact ⟨r,s,t,nz'''⟩

theorem support (F : RowSum sw tw xi f) (G : ColSum sw mu g) (H : ColSum tw nu h)
    (w : ∀ i, nu i ≤ n/32) (nz : overlap f g h ≠ 0) :
    content n (fun z => (row xi z).val) (col xi) ≤
      (2*(n:ℝ))^(area nu) * boxesProd mu (2*n) := by
  obtain ⟨r,s,t,ne⟩ := pair_exists F G H nz
  let map := (F.loc r).symm.trans (Equiv.sumCongr (G.loc s) (H.loc t))
  refine column_estimate xi mu nu w map ?_
  intro x y
  obtain ⟨u,rfl⟩ := (F.loc r).surjective x
  obtain ⟨v,rfl⟩ := (F.loc r).surjective y
  intro eq same
  have bd (i : V) : col nu (H.loc t i) < n/32 := (H.loc t i).2.isLt.trans_le (w _)
  rcases u with u|u <;> rcases v with v|v <;>
    simp [map,mark] at same
  · by_cases he : u = v
    · rw [he]
    exact (ne (cross_left (sw u v) (F.symL r u v eq) (G.antisym s u v he same))).elim
  · have := bd v;omega
  · have := bd u;omega
  · by_cases he : u = v
    · rw [he]
    exact (ne (cross_right (tw u v) (F.symR r u v eq) (H.antisym t u v he same))).elim

#print axioms support
end PriorCheck.Branch