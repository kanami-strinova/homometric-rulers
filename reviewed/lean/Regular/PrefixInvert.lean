import PrefixReduce
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable {A : Pattern n}

theorem detect (h : ∀ _ : Fin n, Profile (n-1) W z) (room : n ≤ Fintype.card V)
    (s : ∀ j, SignMatrix (W j)) (sa : Simple A) :
    ((∑ j, z j * ∑ f, term A (W j) f) = 0) ↔
      ((∑ j, z j * histogram upper A (W j)) = 0) := by
  have nz : (aut A:ℤ) ≠ 0 := by exact_mod_cast (aut_pos A).ne'
  rw [reduce_hist h room s sa, mul_eq_zero]
  exact or_iff_right nz

theorem invert (s : ∀ j, SignMatrix (W j))
    (hz : ∀ A : Pattern n, Simple A → (∑ j, z j * histogram upper A (W j)) = 0) :
    Profile n W z := by
  let v : ↥(graphs n) → ℤ := fun F => ∑ j, z j * countType (W j) F.val
  have clean (A : Pattern n) (sa : Simple A) : coord v A = 0 := by
    have exp (j : J) : histogram upper A (W j) =
        ∑ F : ↥(graphs n), (countType (W j) F.val:ℤ) * kernel upper A F.val := by
      rw [hist_expansion (s j)]
      exact (sum_attach (graphs n) (fun F => (countType (W j) F:ℤ) * kernel upper A F)).symm
    have t := hz A sa
    simp only [exp,mul_sum,←mul_assoc] at t
    rw [sum_comm] at t
    simpa only [coord,v,sum_mul] using t
  intro F
  by_cases ok : F ∈ graphs n
  · exact coord_zero v clean ⟨F,ok⟩
  exact sum_eq_zero fun j _ => by rw [no_other_types (s j) ok,Nat.cast_zero,mul_zero]

#print axioms detect
#print axioms invert
end SRGAudit.Plant.Prefix
