import LowerModel

open Finset Joint.Runs
noncomputable section
namespace Lower

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Elementary elimination. Rows and columns may have different index types.
    The proof needs no determinant, choice of a basis or spectral theorem. -/
theorem solve (I : Finset α) (J : Finset β) (A : α → β → ℝ)
    (sizes : I.card = J.card)
    (ker : ∀ f : β → ℝ, (∀ i ∈ I, ∑ j ∈ J, A i j * f j = 0) →
      ∀ j ∈ J, f j = 0) (y : α → ℝ) :
    ∃ f : β → ℝ, ∀ i ∈ I, ∑ j ∈ J, A i j * f j = y i := by
  classical
  induction J using Finset.induction_on generalizing I A y with
  | empty =>
    have e : I = ∅ := card_eq_zero.mp sizes
    exact ⟨fun _ => 0,by simp [e]⟩
  | @insert j J hJ ih =>
    have pivot : ∃ i ∈ I, A i j ≠ 0 := by
      by_contra! he
      have u := ker (fun k => if k=j then 1 else 0)
        (by intro i hi; simp [he i hi]) j (mem_insert_self ..)
      simp at u
    obtain ⟨i,hi,p⟩ := pivot
    let B (k : α) (l : β) := A k l - A k j / A i j * A i l
    let plug (x : ℝ) (f : β → ℝ) (k : β) :=
      if k=j then (x-∑ l ∈ J, A i l*f l)/A i j else f k
    have elim (x : ℝ) (f : β → ℝ) (k : α) :
        (∑ l ∈ insert j J, A k l * plug x f l) =
        (∑ l ∈ J, B k l * f l) + A k j / A i j * x := by
      rw [sum_insert hJ]
      have off : ∀ l ∈ J, A k l * plug x f l = A k l * f l := by
        intro l hl
        have ne : l ≠ j := by intro e; apply hJ; rw [←e]; exact hl
        simp [plug,ne]
      rw [sum_congr rfl off]
      unfold B
      simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,plug,if_pos rfl]
      field_simp
      ring
    have at_pivot (f : β → ℝ) :
        (∑ l ∈ J, B i l * f l) = 0 := by simp [B,div_self p]
    have injective : ∀ f : β → ℝ, (∀ k ∈ I.erase i, ∑ l ∈ J, B k l * f l = 0) →
        ∀ l ∈ J, f l = 0 := by
      intro f z l hl
      have h := ker (plug 0 f) (by
        intro k hk
        rw [elim,mul_zero,add_zero]
        by_cases e : k=i
        · subst k; exact at_pivot f
        · exact z _ (mem_erase.mpr ⟨e,hk⟩)) l (mem_insert_of_mem hl)
      have ne : l ≠ j := by intro e; apply hJ; rw [←e]; exact hl
      simpa [plug,ne] using h
    have size : (I.erase i).card = J.card := by
      rw [card_erase_of_mem hi,sizes,card_insert_of_not_mem hJ];omega
    obtain ⟨f,hf⟩ := ih (I.erase i) B size injective (fun k => y k - A k j / A i j * y i)
    refine ⟨plug (y i) f,?_⟩
    intro k hk
    rw [elim]
    by_cases e : k=i
    · subst k;rw [at_pivot,div_self p,one_mul,zero_add]
    · rw [hf _ (mem_erase.mpr ⟨e,hk⟩),sub_add_cancel]

theorem inverse (I : Finset α) (A : α → α → ℝ)
    (ker : ∀ f : α → ℝ, (∀ i ∈ I, ∑ j ∈ I, A i j * f j = 0) →
      ∀ j ∈ I, f j = 0) :
    ∃ K : α → α → ℝ, ∀ x ∈ I, ∀ y ∈ I,
      (∑ i ∈ I, A x i * K i y) = if x=y then 1 else 0 := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice
    (fun y => solve I I A rfl ker (fun x => if x=y then 1 else 0))
  exact ⟨fun i y => f y i,fun x hx y _ => h y x hx⟩

lemma row_identity (S : Finset ℤ) (δ : ℝ) (f : ℤ → ℝ) {x : ℤ} (hx : x ∈ S) :
    ∑ y ∈ S, maCov δ x y * f y =
      f x - (1-δ)/2*((if x-1 ∈ S then f (x-1) else 0) +
        (if x+1 ∈ S then f (x+1) else 0)) := by
  have row (y : ℤ) : maCov δ x y * f y = (if y=x then f y else 0) -
      (1-δ)/2*((if y=x-1 then f y else 0) + (if y=x+1 then f y else 0)) := by
    have e : |x-y|=1 ↔ y=x-1 ∨ y=x+1 := by rw [abs_eq (by decide : (0:ℤ) ≤ 1)];omega
    simp only [maCov,e]
    split_ifs <;> first | ring1 | omega
  simp only [row,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_ite_eq',hx,if_true]

/-- At the boundary an extremum cannot propagate beyond the first site
    attaining the maximum. This proves nonsingularity for any finite set. -/
theorem covariance_inverse (S : Finset ℤ) {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ K : ℤ → ℤ → ℝ, ∀ x ∈ S, ∀ y ∈ S, (∑ i ∈ S, maCov δ x i * K i y) =
      if x=y then 1 else 0 := by
  apply inverse
  intro f ker j hj
  by_contra nz
  obtain ⟨m,hm,maxi⟩ := exists_max_image S (fun x => |f x|) ⟨j,hj⟩
  let B := |f m|
  have bp : 0 < B := (abs_pos.mpr nz).trans_le (maxi j hj)
  let T := S.filter (fun i => |f i|=B)
  obtain ⟨x,hx,low⟩ := exists_min_image T id ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  let u := if x-1 ∈ S then f (x-1) else 0
  let v := if x+1 ∈ S then f (x+1) else 0
  have a : |u| < B := by
    unfold u
    split
    next h =>
      refine lt_of_le_of_ne (maxi _ h) ?_
      intro eq
      have p : x ≤ x-1 := low _ (mem_filter.mpr ⟨h,eq⟩)
      omega
    next => simpa using bp
  have b : |v| ≤ B := by
    unfold v
    split
    next h => exact maxi _ h
    next => simpa using bp.le
  have e := ker x hs
  rw [row_identity S δ f hs, sub_eq_zero] at e
  change f x = (1-δ)/2 * (u+v) at e
  rw [e,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (1-δ)/2 by linarith)] at he
  have t := abs_add_le u v
  linarith only [he,t,a,b,mul_nonneg hn (abs_nonneg (u+v))]

#print axioms solve
#print axioms inverse
#print axioms row_identity
#print axioms covariance_inverse
end Lower

