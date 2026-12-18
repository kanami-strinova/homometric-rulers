import Repair
open Finset
noncomputable section
namespace SRGAudit.Avoidance
variable {E Ω X : Type} [DecidableEq X] [DecidableEq E] [DecidableEq Ω] [Fintype E]

def through (D : E → Finset X) (x : X) : Finset E :=
  univ.filter fun i => x ∈ D i

def near (D : E → Finset X) (i : E) : Finset E := (D i).biUnion (through D)

omit [DecidableEq Ω] in
theorem incidence_cost (D : E → Finset X) (p : E → ℝ) (pos : ∀ i, 0 ≤ p i)
    (k : ℕ) (hsize : ∀ i, (D i).card ≤ k)
    (budget : ∀ x, 4 * (k : ℝ) * (∑ j ∈ through D x, p j) ≤ 1) (hk : 0 < k)
    (i : E) : 4 * ∑ j ∈ near D i, p j ≤ 1 := by
  have hh : (∑ j ∈ near D i, p j) ≤ ∑ x ∈ D i, ∑ j ∈ through D x, p j := by
    let A := near D i
    have sub : ∀ x ∈ D i, through D x ⊆ A := fun x hx j hj => mem_biUnion.mpr ⟨x,hx,hj⟩
    have aux : (∑ x ∈ D i, ∑ j ∈ through D x, p j) =
        ∑ x ∈ D i, ∑ j ∈ A, if j ∈ through D x then p j else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      have e : A.filter (fun j => j ∈ through D x) = through D x := by
        ext j
        exact ⟨fun hj => (mem_filter.mp hj).2, fun hj => mem_filter.mpr ⟨sub x hx hj,hj⟩⟩
      rw [e]
    rw [aux, sum_comm]
    refine sum_le_sum ?_
    intro j hj
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hj
    have h := single_le_sum (f := fun t => if j ∈ through D t then p j else 0)
      (fun t (_ : t ∈ D i) => by dsimp only; split <;> simp [pos]) hx
    simpa only [if_pos he] using h
  have e := sum_le_sum (s:=D i) (fun x _ => budget x)
  rw [← mul_sum, sum_const, nsmul_eq_mul, mul_one] at e
  have c : ((D i).card : ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr (hsize i)
  have positive : (0:ℝ) < k := Nat.cast_pos.mpr hk
  apply le_of_mul_le_mul_left _ positive
  have hhh := mul_le_mul_of_nonneg_left hh positive.le
  linarith

theorem row_isolation (U : Finset Ω) (hu : U.Nonempty) (B : E → Finset Ω)
    (D : E → Finset X) (p : E → ℝ) (W : E → Type) [∀ i, Fintype (W i)]
    (R : ∀ i, Repair U B (near D) p i (W i)) (pos : ∀ i, 0 ≤ p i)
    (k : ℕ) (hk : 0 < k) (hsize : ∀ i, (D i).card ≤ k)
    (hne : ∀ i, (D i).Nonempty)
    (budget : ∀ x, 4 * (k : ℝ) * (∑ j ∈ through D x, p j) ≤ 1) :
    ∃ w ∈ U, ∀ i, w ∉ B i := by
  have self : ∀ i, i ∈ near D i := by
    intro i
    obtain ⟨x,hx⟩ := hne i
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨w,hw,h⟩ := avoid_by_repairs hu W R pos self
     (incidence_cost D p pos k hsize budget hk) univ
  exact ⟨w,hw,fun i => h i (mem_univ _)⟩
end SRGAudit.Avoidance
