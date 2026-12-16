import RawGrid
import PlanProof
import TileProof
import AuxProof
import TransferInfo
open Finset DirectPair
noncomputable section
namespace Pack

/-- Discharge the whole geometry obligation with fixed constants. -/
theorem build : Lower.Build 30240000 16008 2000 (10^140) 10 Hbudget costC costK := by
  intro d M n ten big _ size _ pl mask R S aux co
  have dn : 100*(6*M+6) ≤ n := by
    rw [size]
    exact Nat.le_mul_of_pos_right _ (pow_pos (show 0 < M by omega) 4)
  obtain ⟨p⟩ := plan_exists (by omega) pl
  obtain ⟨V,X,Y,ti⟩ := tile_exists (DigitLink.good_colours big ten rfl co) co size
  obtain ⟨A,ap⟩ := aux_exists (by omega) dn aux p ti
  have sz : Digits.n (6*M+6) (M^4)=(n:ℤ) := by
    unfold Digits.n Digits.p
    exact_mod_cast size.symm
  exact ⟨allU p X Y A,V,v n,make ti ap sz (by omega)⟩

#print axioms build
end Pack

namespace Lower

/-- Arbitrary real budgets, both signs and the full transition window. -/
theorem joint_lower :
    ∃ Q₀ L : ℝ, 0 < Q₀ ∧ 0 < L ∧
      ∀ (d : ℕ) (Q δ X : ℝ), Q₀ ≤ Q → Q ≤ d → 0 ≤ δ → δ ≤ 1 →
        0 ≤ X → δ*X^2 ≤ 1 → X^5 ≤ Q →
        ∃ A B u v, FisherPair d Q δ A B u v ∧
          X^3 ≤ L * (total d u / total d v) := by
  obtain ⟨q,L,hq,hl,all⟩ := full_range (by decide) (by decide) (by decide) Pack.build
  exact ⟨q,L,hq,hl,fun d Q δ X lo up hn hu xp fit cap =>
    fisher_transfer hn hu (all d Q δ X lo up hn hu xp fit cap)⟩

/-- At a spectral zero: the fifth power form of the three-fifths lower bound.
The pair and its two joint information inverses are witnesses, not inputs. -/
theorem three_fifths :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 < C ∧
      ∀ (d : ℕ) (Q : ℝ), Q₀ ≤ Q → Q ≤ d →
        ∃ A B u v, FisherPair d Q 0 A B u v ∧
          Q^3 ≤ C * (total d u / total d v)^5 := by
  obtain ⟨q,L,_,hl,all⟩ := joint_lower
  refine ⟨max 1 q,32^3*L^5,le_max_left ..,by positivity,?_⟩
  intro d Q lo hd
  have q1 := (le_max_left ..).trans lo
  obtain ⟨r,hr,h,u⟩ := Joint.pickScale Q d q1 hd
  have rp : 0 ≤ r := by linarith
  obtain ⟨A,B,f,g,ok,ineq⟩ := all d Q 0 (r/2) ((le_max_right ..).trans lo) hd
    le_rfl zero_le_one (by positivity) (by norm_num) (by linarith)
  refine ⟨A,B,f,g,ok,?_⟩
  calc
    Q^3 ≤ (r^5)^3 := pow_le_pow_left₀ (by linarith) h _
    _ = 32^3*((r/2)^3)^5 := by ring
    _ ≤ 32^3*(L*(total d f / total d g))^5 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ineq _) (by norm_num)
    _ = _ := by ring

#print axioms joint_lower
#print axioms three_fifths
end Lower
