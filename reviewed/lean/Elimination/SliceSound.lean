import SliceGraph
open Finset
namespace Chol.Packed
open Cert Bellman Pareto
variable {g : Rows} {b z i n x : Nat} {T : Finset Nat} {e f s : Table}

/-- A zero rejection mask simultaneously proves the three Bellman inequalities
    at every state in this block where x is still live. -/
theorem Lane.sound (a : Lane b z i T) (sy : Sym (edge g)) (sub : T ⊆ range n)
    (hx : x ∉ T) (h : verify g b z n x e f s = 0) :
    let d := (nb (residual (edge g) T) (range n \ T) x).card
    label e b (insert x T) ≤ label e b T + edges d ∧
    label f b (insert x T) ≤ label f b T + flops d ∧
    label s b (insert x T) ≤ label s b T + score d := by
  have hm : (ones b).testBit i = true := by simp [ones_bit,a.below]
  have hf : (flags b z x).testBit i = false :=
    Bool.eq_false_iff.mpr (mt (a.flags_bit x).mp hx)
  have k := congrArg (fun m : Nat => m.testBit i) h
  simp only [verify,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,hm,hf] at k
  simp only [Bool.true_xor,Bool.not_false,Bool.true_and,Nat.zero_testBit,
    Bool.or_eq_false_iff,bad_bit i _ hm,read_plus,read_times,read_inc,hm,read,
    a.read_next hx,a.read_here,a.degree_exact sy sub] at k
  unfold score flops edges
  simp only [Bool.toNat_true,Bool.toNat_false,zero_add,pow_two] at *
  exact ⟨k.1.1,k.1.2,by omega⟩

def passed (g : Rows) (b n : Nat) (e f s : Table) : Prop :=
  ∀ z < 2^(n-b), block g b z n e f s = true

/-- Soundness does not require the supplied tables to be optimizers. -/
theorem all_bounds (sy : Sym (edge g)) (bn : b ≤ n)
    (h : passed g b n e f s)
    (h0 : label e b ∅ = 0 ∧ label f b ∅ = 0 ∧ label s b ∅ = 0) :
    Bounds (edge g) (range n) edges (label e b) ∧
    Bounds (edge g) (range n) flops (label f b) ∧
    Bounds (edge g) (range n) score (label s b) := by
  have st (T : Finset Nat) (sub : T ⊆ range n) (x : Nat) (hx : x ∈ range n \ T) :
      let d := (nb (residual (edge g) T) (range n \ T) x).card
      label e b (insert x T) ≤ label e b T + edges d ∧
      label f b (insert x T) ≤ label f b T + flops d ∧
      label s b (insert x T) ≤ label s b T + score d := by
    let z := mask T / 2^b
    let i := mask T % 2^b
    have a : Lane b z i T := ⟨Nat.mod_lt _ (Nat.two_pow_pos _),(Nat.div_add_mod ..).symm⟩
    have zh : z < 2^(n-b) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
      rw [← pow_add,Nat.sub_add_cancel bn]
      exact mask_lt sub
    have hx' := mem_sdiff.mp hx
    have c := List.all_eq_true.mp (h z zh) x (List.mem_range.mpr (mem_range.mp hx'.1))
    exact a.sound sy sub hx'.2 (eq_of_beq c)
  exact ⟨⟨h0.1,fun T sub x hx => (st T sub x hx).1⟩,
    ⟨h0.2.1,fun T sub x hx => (st T sub x hx).2.1⟩,
    ⟨h0.2.2,fun T sub x hx => (st T sub x hx).2.2⟩⟩

#print axioms Lane.sound
#print axioms all_bounds
end Chol.Packed