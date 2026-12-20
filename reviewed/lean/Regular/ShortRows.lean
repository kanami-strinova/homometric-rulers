import ShortGate
import ShortElim
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

variable (p : Placement r k m)
def row : Option (Index r k) → Switch m → ℤ
  | none => fun _ => 1
  | some j => fun b => ∑ f, Nec.term (graph j) (host p b) f

theorem pair (z : Option (Index r k) → ℤ) (i : Index r k) :
    (∑ b, column p i b * ∑ j, z j * row p j b) =
    ∑ j, z (some j) * entry p j i := by
  simp only [Fintype.sum_option,row,mul_one,mul_add,sum_add_distrib]
  rw [← sum_mul,balanced,zero_mul,zero_add]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  simp only [entry,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Walsh isolation gives full row rank, including the row of constants. -/
theorem independent_rows (z : Option (Index r k) → ℤ)
    (rel : ∀ b, (∑ j, z j * row p j b) = 0) : ∀ j, z j = 0 := by
  have none_left (j : Index r k) : z (some j) = 0 := by
    by_contra h
    let S := univ.filter (fun a : Index r k => z (some a) ≠ 0)
    obtain ⟨i,hi,hmax⟩ := exists_max_image S orderOf ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have he := pair p z i
    simp only [rel,mul_zero,sum_const_zero] at he
    have vanish (a : Index r k) (_ : a ∈ univ) (hne : a ≠ i) :
        z (some a) * entry p a i = 0 := by
      by_cases hz : z (some a) = 0
      · rw [hz,zero_mul]
      · rw [off p a i (hmax a (mem_filter.mpr ⟨mem_univ _,hz⟩)) hne.symm,mul_zero]
    rw [sum_eq_single i vanish (fun e => (e (mem_univ _)).elim)] at he
    exact (mul_ne_zero (mem_filter.mp hi).2 (diag p i).ne') he.symm
  rintro (_|j)
  · have h := rel (fun _ => false)
    simpa only [Fintype.sum_option,row,mul_one,none_left,zero_mul,sum_const_zero,add_zero] using h
  · exact none_left j

/-- Select actual hosts, rather than arbitrary linear combinations of hosts. -/
theorem select_hosts :
    ∃ U : Finset (Switch m), U.card = Fintype.card (Index r k) + 1 ∧
      ∀ z : ↥U → ℤ, (∀ i, (∑ b : ↥U, z b * row p i b.val) = 0) → ∀ b, z b = 0 := by
  obtain ⟨U,_,e,col⟩ := minor univ univ (row p)
    (fun z hz i _ => independent_rows p z (fun b => hz b (mem_univ _)) i)
  rw [card_univ,Fintype.card_option] at e
  refine ⟨U,e,?_⟩
  intro z hz b
  let y := fun a => if h : a ∈ U then z ⟨a,h⟩ else 0
  have hy (i) (_ : i ∈ univ) : (∑ a ∈ U, y a * row p i a) = 0 := by
    rw [sum_subtype U (p:=fun a => a ∈ U) (fun _ => Iff.rfl)]
    simpa only [y,dif_pos (Subtype.property _),Subtype.coe_eta] using hz i
  have h := col y hy b b.property
  simpa only [y,dif_pos b.property,Subtype.coe_eta] using h

#print axioms independent_rows
#print axioms select_hosts
end SRGAudit.Plant.Short
