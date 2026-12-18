import FractionsSRG
import MarginBasis
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Nec
open Bridge
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {W W' : V → V → ℤ}
variable {A : Pattern n}

variable {m : ℕ}
def combination (W : Hosts n m) (x : Cores n → ℚ) (F : Types n) :=
  ∑ j, x j * (increment W j F : ℚ)

lemma one_expansion (W : Hosts n m)
    (ind : ∀ z : Cores n → ℤ, (∀ F, (∑ j, z j * increment W j F) = 0) → ∀ j, z j = 0)
    (x y : Cores n → ℚ) (eq : combination W x = combination W y) : x = y := by
  obtain ⟨d,hd,z,e⟩ := clear (fun j => x j - y j)
  have h (F) : (∑ j, z j * increment W j F) = 0 := by
    apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero,e,mul_assoc,←mul_sum,sub_mul,sum_sub_distrib]
    exact mul_eq_zero_of_right d (sub_eq_zero.mpr (congrFun eq F))
  funext i
  have t := e i
  rw [ind z h i, Int.cast_zero] at t
  exact sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left hd)

lemma in_space (W : Hosts n m)
    (good : ∀ j, ∀ A : Pattern n, Simple A → ¬ Core A → coord (increment W j) A = 0)
    (x : Cores n → ℚ) : Allowed (combination W x) := by
  intro A sa bad
  simp only [ratCoord,combination,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [←mul_sum]
  apply mul_eq_zero_of_right
  have e := congrArg (fun t : ℤ => (t:ℚ)) (good j A sa bad)
  simpa only [coord,Int.cast_sum,Int.cast_mul,Int.cast_zero] using e

/-- The basis uses a single base graph. The image of the combination
map is precisely the kernel of the excluded-pattern coordinates. -/
theorem rational_basis (lo : 4 ≤ n)
    (big : threshold ((types n).card*n) n ≤ m) :
    ∃ W : Hosts n m, (∀ ms, regular (W ms)) ∧
      (∀ j, ∀ k < n, ∀ F : SignGraph k, countType (W []) F = countType (W [j]) F) ∧
      (Fintype.card (Cores n) = (types n).card) ∧
      (∀ x : Cores n → ℚ, Allowed (combination W x)) ∧
      (∀ v : Types n → ℚ, Allowed v → ∃! x : Cores n → ℚ, combination W x = v) := by
  obtain ⟨W,reg,shared,good,ind,span⟩ := basis lo big
  refine ⟨W,reg,shared,Fintype.card_coe _,in_space W good,?_⟩
  intro v hv
  obtain ⟨d,hd,z,eq,hz⟩ := rat_integral v hv
  have mp : (multiple n m:ℚ) ≠ 0 := by unfold multiple; positivity
  let x := fun j : Cores n => (coord z (rep j):ℚ) / ((multiple n m:ℚ)*d)
  have ex : combination W x = v := by
    funext F
    apply mul_left_cancel₀ (mul_ne_zero mp hd)
    calc
      _ = ∑ j, (coord z (rep j):ℚ) * (increment W j F:ℚ) := by
        rw [combination,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold x
        rw [←mul_assoc,mul_div_cancel₀ _ (mul_ne_zero mp hd)]
      _ = _ := by
        have h := congrArg (fun t : ℤ => (t:ℚ)) (span z hz F)
        simpa only [Int.cast_sum,Int.cast_mul,eq,mul_assoc] using h.symm
  exact ⟨x,ex,fun y hy => one_expansion W ind y x (hy.trans ex.symm)⟩

#print axioms rational_basis
end SRGAudit.Plant.Nec
