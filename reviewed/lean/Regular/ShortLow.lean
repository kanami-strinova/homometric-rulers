import ShortSigns
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

variable (p : Placement r k m)

theorem inj_low (hr : r ≤ k) (hn : n ≤ r) {A : Pattern n} (sa : Simple A)
    (b c : Switch m) :
    injMoment (bits (Fin m)) (label p) (sig p b) A =
    injMoment (bits (Fin m)) (label p) (sig p c) A := by
  let w := bits (Fin m)
  have same (f : Fin n → X m)
      (ok : ∀ x, (∑ y, parity A f x y • label p x y) = 0) :
      phase A (sig p b) f = phase A (sig p c) f :=
    (phase_low p hr hn sa f ok b).trans (phase_low p hr hn sa f ok c).symm
  have me : moment w (label p) (sig p b) A = moment w (label p) (sig p c) A := by
    rw [evaluate,evaluate]
    congr 1
    refine sum_congr rfl ?_
    intro f _
    by_cases h : Valid A (label p) f
    · rw [if_pos h,if_pos h,same f (project w.two _ _ _ h)]
    · rw [if_neg h,if_neg h]
  have ce := collision_identity w (label p) A (sig p b)
  rw [me] at ce
  have ce' := collision_identity w (label p) A (sig p c)
  have e : (∑ f, phase A (sig p b) f * collision w (label p) A f) =
      ∑ f, phase A (sig p c) f * collision w (label p) A f := by
    refine sum_congr rfl ?_
    intro f _
    by_cases ok : ∀ x, (∑ y, parity A f x y • label p x y) = 0
    · rw [same f ok]
    · obtain ⟨x,hx⟩ := not_forall.mp ok
      rw [collision_cancel w (label p) A f x hx,mul_zero,mul_zero]
  exact sub_right_inj.mp ((ce.trans e).trans ce'.symm)

theorem common_profile (hr : r ≤ k) (hn : n ≤ r) (b c : Switch m)
    (F : Fin n → Fin n → ℤ) : countType (host p b) F = countType (host p c) F := by
  refine lower_profile (reg p b).1 (reg p c).1 ?_ F
  intro z
  obtain ⟨sym,loop,small⟩ := graph_props z
  unfold host
  rw [edgeSum_eq _ _ _ upper orient _ sym loop,edgeSum_eq _ _ _ upper orient _ sym loop]
  exact inj_low p hr hn ⟨sym,loop,small⟩ b c

/-- Integrating the unrestricted signed coordinate against a Walsh character
    counts all valid maps with precisely the requested marked projection. -/
theorem transform {A : Pattern n} (sa : Simple A) (u : Switch m) :
    (∑ b, Walsh.char b u * ∑ f, Nec.term A (host p b) f) =
    (Fintype.card (X m) : ℤ)^n * ∑ f : Fin n → X m,
      if Valid A (label p) f ∧ u = code p (parity A f) then
        (2:ℤ)^Fintype.card (Edge m) else 0 := by
  simp only [full_moment p sa, evaluate, Fintype.card_fin]
  simp only [mul_left_comm (Walsh.char _ u),← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro f _
  by_cases hv : Valid A (label p) f
  · simp only [if_true,phase_walsh,Walsh.ortho,hv,true_and]
  · simp [hv]

#print axioms common_profile
#print axioms transform
end SRGAudit.Plant.Short
