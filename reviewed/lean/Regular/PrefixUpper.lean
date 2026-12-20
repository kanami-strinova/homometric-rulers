import PrefixInvert
import PrefixComponents
import ShortTypes
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable {d l μ : ℤ}

def vanishes (r k : ℕ) (W : J → V → V → ℤ) (z : J → ℤ) :=
  ∀ i : Short.Index r k, (∑ j, z j * ∑ f, term (Short.graph i) (W j) f) = 0

theorem on_allowed (s : ∀ j, SignMatrix (W j)) (room : k ≤ Fintype.card V)
    (col : vanishes r k W z)
    (hn : n+1 ≤ k) (h : Profile n W z) (A : Pattern (n+1)) (ha : Short.Allowed r A) :
    (∑ j, z j * histogram upper A (W j)) = 0 := by
  let b : ↥(Short.kinds r (n+1)) := ⟨copiesOf A,Short.orbit_member ha⟩
  let i : Short.Index r k := ⟨⟨n,hn⟩,b⟩
  have model : (∑ j, z j * ∑ f, term (Short.model b) (W j) f) = 0 := col i
  have same := (detect (fun _ : Fin (n+1) => h)
    (hn.trans room) s (Short.model_allowed b).1).mp model
  have orbit : copiesOf (Short.model b) = copiesOf A := Short.model_eq b
  simpa only [histogram,kernel,orbit] using same

theorem prefix_upper (rk : r ≤ k) (room : k ≤ Fintype.card V)
    (s : ∀ j, Common (W j) d l μ)
    (fix : ∀ j l, ∀ F : SignGraph r, countType (W j) F = countType (W l) F)
    (bal : (∑ j, z j) = 0)
    (col : vanishes r k W z) : ∀ n ≤ k, Profile n W z := by
  have sign : ∀ j, SignMatrix (W j) := fun j => (s j).toSignMatrix
  intro n
  induction n with
  | zero =>
    intro _
    refine invert sign fun A sa => (detect (fun i : Fin 0 => Fin.elim0 i)
      (Nat.zero_le _) sign sa).mp ?_
    simp [term,← sum_mul,bal]
  | succ n ih =>
    intro hn
    have h := ih (Nat.le_of_succ_le hn)
    refine invert sign fun A sa => ?_
    by_cases ok : Short.Allowed r A
    · exact on_allowed sign room col hn h A ok
    have bad : ¬∀ x, 3 ≤ (neigh A x).card ∧ r < (univ.filter (reach A x)).card :=
      fun yes => ok ⟨sa,yes⟩
    obtain ⟨x,b⟩ := not_forall.mp bad
    apply (detect (n:=n+1) (W:=W) (z:=z) (fun _ => h) (hn.trans room) sign sa).mp
    by_cases low : (neigh A x).card ≤ 2
    · exact weighted_low h (hn.trans room) s sa x low
    exact small_component h (hn.trans room) fix (rk.trans room) sa x
      (le_of_not_gt (fun t => b ⟨by omega,t⟩))

/-- Affine relations on D_k in a D_r-fibre are detected by one unrestricted
    signed homomorphism sum per allowed orbit, including disconnected ones. -/
theorem equivalence (rk : r ≤ k) (room : k ≤ Fintype.card V)
    (s : ∀ j, Common (W j) d l μ)
    (fix : ∀ j l, ∀ F : SignGraph r, countType (W j) F = countType (W l) F)
    (bal : (∑ j, z j) = 0) : Profile k W z ↔ vanishes r k W z :=
  ⟨fun h i => smaller_T h room (Short.weight_le i) (Short.graph i),
   fun h => prefix_upper rk room s fix bal h k le_rfl⟩

#print axioms prefix_upper
#print axioms equivalence
end SRGAudit.Plant.Prefix
