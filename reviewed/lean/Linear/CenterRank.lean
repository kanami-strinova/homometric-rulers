import ColMoments
import OneRow
import LinearSymmetry
import RowBridge
import FiberCounts
open Finset
noncomputable section
namespace LinearCode.Law

theorem covariance_of_counts {V B : Type} [Zero V] [Fintype V] [DecidableEq V]
    [Fintype B] [Nonempty B] {F : B → V → V} {q : ℝ}
    (hs : PairSymm F) (hp : 1 < P V) (hq : 1 ≤ q)
    (hz : ∀ b, S F b 0 = q-1)
    (hy : ∀ b y, y ≠ 0 → S F b y = 0 ∨ S F b y = q) (x : V → V → ℝ) :
    (P V - 1) * (∑ b, (∑ u ∈ rows V, ∑ y, D F b u y * x u y)^2) ≤
      num B * q * ∑ u ∈ rows V, RowCov.energy univ (x u) :=
  bridge F _ hp hs (row_variance hq hs hp hz) (capT hs hp hq hz hy) x

variable {k r : ℕ}
lemma pair_rank : PairSymm (matrixLaw k r) := by
  intro u v w z hu hv hw hz' ne ne'
  exact rank_symmetry hu hv ne hw hz' ne'

abbrev dim (k r : ℕ) := (2:ℝ)^(k+r)
abbrev delta (d q : ℝ) := (d*(q-2)+1)/(d-1)^2

lemma row_count (k r : ℕ) : P (Vec k r) = dim k r - 1 := by
  unfold P rows dim
  rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,sizeVec]
  simp

lemma act_add (A B : Mat k r) (x : Vec k r) :
    act (A+B) x = act A x + act B x := by
  simp only [act,Prod.fst_add,Prod.snd_add,ev_add]
  ac_rfl

def shift (v : Vec k r) : Vec k r ≃ Vec k r :=
  ⟨fun x => x+v, fun x => x+v,fun x => by dsimp; rw [add_assoc,doubleV,add_zero],
   fun x => by dsimp; rw [add_assoc,doubleV,add_zero]⟩

lemma rearrange (a : Mat k r) (b : Noise k r) (u y : Vec k r) :
    act (a+b.val) u = y ↔ matrixLaw k r b u = shift (act a u) y := by
  rw [act_add]
  change _ ↔ act b.val u = y + act a u
  constructor
  · rintro rfl
    rw [add_comm (act a u),add_assoc,doubleV,add_zero]
  · intro e
    rw [e,add_comm (act a u),add_assoc,doubleV,add_zero]

variable [Nonempty (Noise k r)]
lemma exact_mean (hd : 2 < dim k r) {u : Vec k r} (hu : u ≠ 0) (y : Vec k r) :
    mean (matrixLaw k r) u y - 1 / dim k r =
      delta (dim k r) (2^r) * ((if 0 = y then 1 else 0) - 1/dim k r) := by
  have hp : 1 < P (Vec k r) := by rw [row_count]; linarith
  have hp' : 0 < dim k r-1 := by linarith
  have dp : 0 < dim k r := by linarith
  unfold delta
  by_cases hy : 0=y
  · subst y
    have h := mean0 pair_rank hp (zero_count k r) hu
    rw [row_count] at h
    rw [if_pos rfl]
    field_simp
    linarith only [congrArg (fun t => (dim k r-1)*(dim k r)^2*t) h,
      congrArg (fun t => dim k r*t) h]
  · have h := mean_other pair_rank hp (zero_count k r) hu (Ne.symm hy)
    rw [row_count] at h
    rw [if_neg hy]
    field_simp
    linarith only [congrArg (fun t => (dim k r)^2*t) h]

#print axioms covariance_of_counts
#print axioms exact_mean
end LinearCode.Law
