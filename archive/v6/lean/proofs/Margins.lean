import DirectPair
import LowerModel

open Finset Filler
noncomputable section
namespace Margins

variable {A I J : Finset ℤ} {D n h d : ℕ} {W : Finset ℕ}

/-- The constant needed at the two margins. -/
def cost : ℕ := 20 * (48 + 2400 * LowMask.K)

lemma move {t : ℤ} (hd : 7 ≤ D)
    (a : I=F D ∨ I=G) (b : J=F D ∨ J=G) :
    ∃ f ∈ I, ∃ g ∈ J, -(4*(D:ℤ)) ≤ f-g ∧ f-g ≤ 4*(D:ℤ) ∧
      t+f-g ∉ LowMask.forbidden D := by
  have i0 : 0 ∈ I := by rcases a with rfl|rfl <;> simp [F,G]
  have j0 : 0 ∈ J := by rcases b with rfl|rfl <;> simp [F,G]
  by_cases z : t ∈ LowMask.forbidden D
  case neg => exact ⟨_,i0,_,j0,by omega,by omega,by simpa using z⟩
  simp only [LowMask.forbidden,mem_insert,mem_singleton] at z
  by_cases sm : t=3 ∨ t = -3
  · rcases a with a|a
    · exact ⟨D,by simp [a,F],_,j0,by omega,by omega,by
        simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
    rcases b with b|b
    · exact ⟨_,i0,D,by simp [b,F],by omega,by omega,by
        simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
    rcases sm with rfl|rfl
    · exact ⟨_,i0,3,by simp [b,G],by omega,by omega,by
        simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
    · exact ⟨3,by simp [a,G],_,j0,by omega,by omega,by
        simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
  rcases a with a|a
  swap
  · exact ⟨3,by simp [a,G],_,j0,by omega,by omega,by
      simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
  rcases b with b|b
  swap
  · exact ⟨_,i0,3,by simp [b,G],by omega,by omega,by
      simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
  by_cases ht : 0 ≤ t
  · exact ⟨_,i0,t,by simp only [b,F,mem_insert,mem_singleton];omega,
      by omega,by omega,by simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩
  · exact ⟨-t,by simp only [a,F,mem_insert,mem_singleton];omega,
      _,j0,by omega,by omega,by simp only [LowMask.forbidden,mem_insert,mem_singleton];omega⟩

def block (A : Finset ℤ) (W : Finset ℕ) (x : ℤ) (I : Finset ℤ) :=
  ∀ f ∈ I, ∀ i ∈ W, x+f+i ∈ A

theorem short {x y : ℤ} (hd : 7 ≤ D) (hn : 100*D ≤ n)
    (mask : BudgetMask.Auxiliary D n W)
    (a : I=F D ∨ I=G) (b : J=F D ∨ J=G)
    (left : block A W x I) (right : block A W y J)
    (lo : -(n:ℤ) ≤ 2*((h:ℤ)-(y-x))) (hi : 2*((h:ℤ)-(y-x)) ≤ n) :
    n ≤ cost*(Lower.bin A h).card := by
  obtain ⟨f,hf,g,hg,u,v,t⟩ := move (t:=(h:ℤ)-(y-x)) hd a b
  have val : (h:ℤ) - ((y+g)-(x+f)) = (h:ℤ)-(y-x)+f-g := by ring
  have sl := DirectPair.difference_lift (h:=h) (left f hf) (right g hg)
  have m := mask.2.2.2.1 _ (show 20*|(h:ℤ) - ((y+g)-(x+f))| ≤ 11*(n:ℤ) by
    rw [abs_eq_max_neg];omega) (by rw [val];exact t)
  rw [Lower.bin_card]
  exact m.trans (Nat.mul_le_mul (by unfold cost;omega) sl)


def tails (A : Finset ℤ) (W : Finset ℕ) (d n : ℕ) (q : ℤ) : Prop :=
  ∃ x y : ℤ, y-x = (d:ℤ)-1-n*q ∧ (∀ i ∈ W, x+i ∈ A) ∧
    ∀ γ ∈ G, ∀ j ∈ W, y-(3-γ)-j ∈ A

lemma terminal_count {t : ℕ} {q : ℤ}
    (mask : BudgetMask.Auxiliary D n W)
    (ht : 10*t ≤ 11*n)
    (eq : (d:ℤ)-1-n*q = h+(t:ℤ)) (cover : tails A W d n q) :
    10*(t+1) ≤ cost*(Lower.bin A h).card := by
  obtain ⟨x,y,a,b,c⟩ := cover
  have l := DirectPair.sum_lift (h:=h) (t:=t) (e:=0) b (c 3 (by simp [G])) (by omega)
  have r := DirectPair.sum_lift (h:=h) (t:=t) (e:=3) b (c 0 (by simp [G])) (by omega)
  have m := mask.2.2.2.2 t ht
  rw [Lower.bin_card]
  have z := m.trans (Nat.mul_le_mul_left _ (Nat.add_le_add l r))
  unfold cost
  rw [← Nat.two_mul] at z
  apply (Nat.mul_le_mul_left 10 z).trans
  exact le_of_eq (by ring)

theorem long (mask : BudgetMask.Auxiliary D n W) (hn : 0 < n) (hh : h < d)
    (cover : ∀ q : ℤ, 0 ≤ q → (n:ℤ)*q ≤ (d:ℤ)-1-h → tails A W d n q) :
    min n (d-h) ≤ cost*(Lower.bin A h).card := by
  let t := ((d:ℤ)-1-h)
  let q := t / n
  let r := (t%n).toNat
  have p : 0 < (n:ℤ) := by omega
  have qp : 0 ≤ q := Int.ediv_nonneg (by unfold t;omega) p.le
  have e : (d:ℤ)-1-h = r+(n:ℤ)*q := by
    unfold q r
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne'), Int.emod_add_ediv]
  have ru : r < n := by
    have a := Int.emod_lt_of_pos t p
    unfold r; omega
  have z := terminal_count (h:=h) (t:=r) mask (by omega) (by omega)
    (cover q qp (by omega))
  by_cases big : n ≤ 10*r
  · omega
  by_cases zero : q = 0
  · rw [zero,mul_zero] at e
    omega
  have e' : (d:ℤ)-1-n*(q-1) = h+((n+r:ℕ):ℤ) := by push_cast;linarith
  have z' := terminal_count (t:=n+r) mask (by omega) e'
    (cover (q-1) (by omega) (by omega))
  omega


/-- Use the actual left and right caps, in the plus orientation.
Only the first offset 0 in F is needed on the left. -/
theorem long_blocks {E v z H B b ℓ T g : ℤ}
    (mask : BudgetMask.Auxiliary D n W) (hn : 0 < n) (hh : h < d)
    (he : E+v = (d:ℤ)-1) (hz : 0 < z) (hH : 0 < H)
    (hb : 0 < b) (hB : 0 < B) (ht : T = (n:ℤ)*(z*H)) (hg : g = B*T*b)
    (hr : (d:ℤ)-1-h < ℓ*g)
    (left : ∀ u s : ℤ, 0 ≤ u → u < H → 0 ≤ s → s < b →
      ∀ f ∈ F D, ∀ i ∈ W, (n:ℤ)*z*u+i+B*T*s+f ∈ A)
    (right : ∀ j r k : ℤ, 0 ≤ j → j < z → 0 ≤ r → r < B → 0 ≤ k → k < ℓ →
      ∀ γ ∈ G, ∀ i ∈ W, E-i-T*r-g*k+(v-((n:ℤ)*j+3-γ)) ∈ A) :
    min n (d-h) ≤ cost*(Lower.bin A h).card := by
  apply long mask hn hh
  intro q lo hi
  obtain ⟨j,u,r,s,k,hj,hj',hu,hu',hr₀,hr',hs,hs',hk,hk',pair⟩ :=
    PlacementV4.terminalPairs E v n z H B b ℓ T g q (by omega) hz hH hB hb ht hg lo (hi.trans_lt hr)
  refine ⟨(n:ℤ)*z*u+B*T*s, E-T*r-g*k+(v-(n:ℤ)*j),?_,?_,?_⟩
  · have e := (pair 0 3 3 0 0).1
    simp only [PlacementV4.caps] at e
    linarith
  · intro i hi'
    convert left u s hu hu' hs hs' 0 (by simp [F]) i hi' using 1
    ring
  · intro γ hγ i hi'
    convert right j r k hj hj' hr₀ hr' hk hk' γ hγ i hi' using 1
    ring


lemma terminal_common {C : ℝ}
    (hh : min n (d-h) ≤ cost*(Lower.bin A h).card) (hc : (cost:ℝ) ≤ C) :
    ((min n (d-h):ℕ):ℝ) ≤ C*(Lower.bin A h).card := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  exact_mod_cast hh

lemma to_common {C : ℝ} (hh : n ≤ cost*(Lower.bin A h).card) (hc : (cost:ℝ) ≤ C) :
    ((min n (d-h):ℕ):ℝ) ≤ C*(Lower.bin A h).card :=
  terminal_common ((min_le_left _ _).trans hh) hc

#print axioms move
#print axioms short
#print axioms terminal_count
#print axioms long
#print axioms long_blocks
#print axioms terminal_common
#print axioms to_common
end Margins
