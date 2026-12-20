import ShapeBag
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {I K D : Type} [Fintype I] [Fintype K] [Fintype D] [LinearOrder D]
variable {b : ℕ}

lemma majorant (part : I → K) (rank : I → ℕ)
    (S : Finset (I → D)) (ord : ∀ f ∈ S, ordered part rank f)
    (x : D → ℝ) (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ 1/2)
    (M : ℕ) (trace : (∑ i, x i) ≤ M) :
    (∑ f ∈ S, ∏ i, x (f i)) ≤ 2^(4*M*Fintype.card K) := by
  let Y := K × D → Fin (Fintype.card I + 1)
  let w := fun g : Y => ∏ p : K × D, x p.2 ^ (g p).val
  calc
    _ = ∑ g ∈ S.image (bag part), w g := by
      rw [sum_image]
      · exact sum_congr rfl fun f _ => weight part f x
      · intro f hf g hg h
        exact recover _ _ (ord f hf) (ord g hg) h
    _ ≤ ∑ g, w g := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ =>
      prod_nonneg fun p _ => pow_nonneg (nn _) _
    _ = ∏ p : K × D, ∑ a : Fin (Fintype.card I + 1), x p.2 ^ a.val := by
      rw [Fintype.prod_sum]
    _ ≤ _ := by
      rw [Fintype.prod_prod_type,pow_mul,←card_univ (α:=K),←prod_const]
      apply prod_le_prod
      · exact fun _ _ => prod_nonneg fun i _ => sum_nonneg fun _ _ => pow_nonneg (nn _) _
      exact fun _ _ => geometric_product x nn small M trace _

def semi (row : I → Fin b) (col : I → ℕ) (f : I → D) :=
  ∀ i j, (row i = row j → col i ≤ col j → f i ≤ f j) ∧
    (col i = col j → row i < row j → f i < f j)

def schur (row : I → Fin b) (col : I → ℕ) (x : D → ℝ) : ℝ :=
  ∑ f ∈ univ.filter (semi row col), ∏ i, x (f i)

theorem normalized (lam : Fin b → ℕ) (mono : Antitone lam)
    (row : I → Fin b) (col : I → ℕ) (box : ∀ i, col i < lam (row i))
    (x : D → ℝ) (nn : ∀ i, 0 ≤ x i) (small : ∀ i, x i ≤ 1/2)
    (M : ℕ) (trace : (∑ i, x i) ≤ M) :
    schur row col x ≤ 2^(4*M*(2*side lam)) := by
  let r := side lam
  let part : I → Fin (2*r) := fun i =>
    ⟨if (row i).val < r then (row i).val else r + col i, by
      have h : (row i).val < r ∨ col i < r := covers lam mono _ _ (box i)
      split <;> omega⟩
  let rank := fun i => (row i).val + col i
  have ord : ∀ f ∈ univ.filter (semi row col), ordered part rank (D:=D) f := by
    intro f hf i j he hl
    have h := (mem_filter.mp hf).2 i j
    have e := congrArg Fin.val he
    simp only [part] at e
    unfold rank at hl
    by_cases same : row i = row j
    · exact h.1 same (by omega)
    · exact (h.2 (by split_ifs at e <;> omega) (by split_ifs at e <;> omega)).le
  simpa only [Fintype.card_fin] using majorant part rank _ ord x nn small M trace

theorem schur_bound (lam : Fin b → ℕ) (mono : Antitone lam)
    (row : I → Fin b) (col : I → ℕ) (box : ∀ i, col i < lam (row i))
    (x : D → ℝ) (nn : ∀ i, 0 ≤ x i) {A : ℝ} (pos : 0 < A) (small : ∀ i, x i ≤ A/2)
    (M : ℕ) (trace : (∑ i, x i) ≤ M*A) :
    schur row col x ≤ A^Fintype.card I * 2^(8*M*side lam) := by
  let y := fun i => x i / A
  have yn : ∀ i, 0 ≤ y i := fun i => div_nonneg (nn i) pos.le
  have ys : ∀ i, y i ≤ 1/2 := fun i => (div_le_iff₀ pos).mpr (by linarith [small i])
  have yt : (∑ i, y i) ≤ M := by
    unfold y
    simp only [div_eq_mul_inv,←sum_mul]
    rw [← div_eq_mul_inv];exact (div_le_iff₀ pos).mpr trace
  have e : schur row col x = A^Fintype.card I * schur row col y := by
    unfold schur
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [←card_univ,←prod_const,←prod_mul_distrib]
    exact prod_congr rfl fun i _ => (mul_div_cancel₀ (x (f i)) pos.ne').symm
  rw [e,show 8*M*side lam=4*M*(2*side lam) by ring]
  exact mul_le_mul_of_nonneg_left (normalized lam mono row col box y yn ys M yt) (by positivity)

#print axioms normalized
#print axioms schur_bound
end PriorCheck.Shape
