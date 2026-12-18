import Transfer
open Finset
open scoped BigOperators
noncomputable section
namespace Ruler
variable {S A B D : Marks} {h t : ℤ} {z : ℝ}

variable {G T F : Marks} {u d : ℤ}

/-- A residue class of nonexceptional high lags and the set of
    displacements of the starts in the associated low lag. -/
structure Row (G T F : Marks) (d u : ℤ) : Prop where
  width : 0 ≤ d
  residue : ∀ h ∈ G, ∃ i, h = (2*d+1)*i + u
  narrow : ∀ t ∈ T, -d ≤ t ∧ t ≤ d
  valid : ∀ h ∈ G, ∀ t ∈ T, t+h ∈ F ∧ t-h ∈ F

lemma Row.sep (row : Row G T F d u) {h k : ℤ} (x : h ∈ G) (y : k ∈ G)
    (lo : h-k ≤ 2*d) (hi : k-h ≤ 2*d) : h=k := by
  obtain ⟨i,ei⟩ := row.residue h x
  obtain ⟨j,ej⟩ := row.residue k y
  have p : 0 ≤ 2*d+1 := by linarith [row.width]
  rcases lt_trichotomy i j with t|t|t
  · linarith [mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) p]
  · rw [ei,ej,t]
  · linarith [mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) p]

lemma packSq (G T F : Marks) (r : ℤ → ℝ) (f : ℤ × ℤ → ℤ)
    (sub : ∀ p ∈ G ×ˢ T, f p ∈ F)
    (inj : ∀ p ∈ G ×ˢ T, ∀ q ∈ G ×ˢ T, f p = f q → p=q) :
    (∑ h ∈ G, ∑ t ∈ T, r (f (h,t)) ^ 2) ≤ ∑ i ∈ F, r i ^ 2 := by
  have s : (G ×ˢ T).image f ⊆ F := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact sub p hp
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun i => (r i)^2) s
    (fun i _ _ => sq_nonneg _)
  rwa [sum_image inj,sum_product] at b

lemma crossPoint {n m a b : ℝ} (p : 0 < m) (l : 0 ≤ n) (h : n ≤ m) :
    |n*(a*b)| ≤ (a^2+b^2)*(m/2) := by
  rw [abs_mul,abs_of_nonneg l]
  have s : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  nlinarith [mul_le_mul_of_nonneg_left s p.le,
    mul_le_mul_of_nonneg_right h (abs_nonneg (a*b))]

theorem crossPacking (row : Row G T F d u) (r N : ℤ → ℝ) {m : ℝ}
    (p : 0 < m) (count : ∀ t ∈ T, 0 ≤ N t ∧ N t ≤ m) :
    (∑ h ∈ G, |(∑ t ∈ T, N t * (r (t+h)*r (t-h))) / m^2|) ≤
       (∑ i ∈ F, (r i)^2)/m := by
  have plus := packSq G T F r (fun x => x.2+x.1) (by
    rintro ⟨h,t⟩ a; obtain ⟨x,y⟩ := mem_product.mp a
    exact (row.valid h x t y).1) (by
    rintro ⟨h,t⟩ a ⟨k,s⟩ b e
    obtain ⟨x,y⟩ := mem_product.mp a
    obtain ⟨w,v⟩ := mem_product.mp b
    have ty := row.narrow t y; have sv := row.narrow s v
    change t+h=s+k at e
    have l : h=k := row.sep x w (by omega) (by omega)
    exact Prod.ext l (show t=s by omega))
  have minus := packSq G T F r (fun x => x.2-x.1) (by
    rintro ⟨h,t⟩ a; obtain ⟨x,y⟩ := mem_product.mp a
    exact (row.valid h x t y).2) (by
    rintro ⟨h,t⟩ a ⟨k,s⟩ b e
    obtain ⟨x,y⟩ := mem_product.mp a
    obtain ⟨w,v⟩ := mem_product.mp b
    have ty := row.narrow t y; have sv := row.narrow s v
    change t-h=s-k at e
    have l : h=k := row.sep x w (by omega) (by omega)
    exact Prod.ext l (show t=s by omega))
  calc
    _ ≤ ∑ h ∈ G, ((∑ t ∈ T, ((r (t+h))^2+(r (t-h))^2)) * (m/2)) * (m^2)⁻¹ := by
      apply sum_le_sum
      intro h _
      rw [abs_div,abs_of_nonneg (sq_nonneg m),div_eq_mul_inv,sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun t ht =>
        crossPoint p (count t ht).1 (count t ht).2)
    _ ≤ ((∑ i ∈ F, (r i)^2)+(∑ i ∈ F, (r i)^2)) * (m/2) * (m^2)⁻¹ := by
      rw [←sum_mul,←sum_mul]
      simp only [sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add plus minus)
        (by positivity)) (by positivity)
    _ = _ := by field_simp; ring
#print axioms crossPacking
end Ruler

