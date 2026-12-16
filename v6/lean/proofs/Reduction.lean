import Aggregation
import DirectPair
import FilterLink

open Finset Joint.Runs
noncomputable section
namespace Lower

/-- These are properties of ordinary integer sets and pairs only.
There is no variance, information or asymptotic ratio in this interface. -/
structure Layout (A B : Finset ℤ) (d M p n : ℕ) (Q C K : ℝ) (J R : Finset ℕ) : Prop where
  valid : DirectPair.Valid A B d Q
  dim : 0 < d
  fit : n ≤ d
  mlo : 10 ≤ M
  plo : M ≤ p
  scale : n = p*M^4
  cp : 0 < C
  kp : 0 < K
  many : (d:ℝ) ≤ K*p*J.card
  special : ∀ h ∈ J, 0 < h ∧ 2*h ≤ d ∧ Isolated A h ∧ (bin A h).card = M-2
  common : ∀ h < d, h ∉ R → (↑(min n (d-h)) : ℝ) ≤ C*(bin A h).card
  rare : ∀ h ∈ R, M < h ∧ h+M+n ≤ d ∧ p ∣ h ∧
    ∃ x : ℤ, ∀ i ∈ Filters.win ((M:ℤ)/4), x+i ∈ B ∧ x+(h:ℤ)+i ∈ B

theorem multiples {d p : ℕ} {R : Finset ℕ} (hp : 0 < p)
    (hr : ∀ h ∈ R, 0 < h ∧ h < d ∧ p ∣ h) :
    p*R.card ≤ d := by
  have a : R.card ≤ (range (d/p)).card := by
    apply card_le_card_of_injOn (fun i => i/p-1)
    · intro i hi
      obtain ⟨l,u,m⟩ := hr i hi
      have x : 0 < i/p := Nat.div_pos (Nat.le_of_dvd l m) hp
      have b : i/p ≤ d/p := Nat.div_le_div_right (le_of_lt u)
      change i/p-1 ∈ range (d/p)
      rw [mem_range]
      omega
    · intro i hi j hj h
      obtain ⟨li,_,mi⟩ := hr i hi
      obtain ⟨lj,_,mj⟩ := hr j hj
      have a := Nat.div_pos (Nat.le_of_dvd li mi) hp
      have b := Nat.div_pos (Nat.le_of_dvd lj mj) hp
      dsimp at h
      rw [← Nat.mul_div_cancel' mi,← Nat.mul_div_cancel' mj]
      exact congrArg (p*·) (by omega)
  rw [card_range] at a
  exact (Nat.mul_le_mul_left _ a).trans (Nat.mul_div_le d p)

variable {A B : Finset ℤ} {d M p n : ℕ} {Q C K δ : ℝ} {J R : Finset ℕ}
variable {u v : ℕ → ℝ}

lemma Layout.npos (L : Layout A B d M p n Q C K J R) : 0 < n := by
  have m : 0 < M := lt_of_lt_of_le (by decide) L.mlo
  have pp := m.trans_le L.plo
  rw [L.scale]
  positivity

lemma Layout.cover (L : Layout A B d M p n Q C K J R) {h : ℕ} (hh : h < d) (hr : h ∉ R) :
    (↑(min n (d-h)) : ℝ) ≤ C*(bin B h).card := by
  rw [bin_card,← L.valid.equal,← bin_card]
  exact L.common h hh hr

theorem Layout.upper (L : Layout A B d M p n Q C K J R)
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (hd : δ*(M:ℝ)^2 ≤ 1)
    (av : Attained B d δ v) :
    (n:ℝ)*total d v ≤ Dconst C*d^2 := by
  have np := L.npos
  have b := L.mlo
  have a := L.plo
  have m : 0 < M := by omega
  have pp : 0 < p := by omega
  have small := multiples (d:=d) (R:=R) pp (by
    intro h he
    obtain ⟨x,y,z,_⟩ := L.rare h he
    exact ⟨by omega,by omega,z⟩)
  refine denominator hn hu av R (M:=M) (p:=p) L.cp (by positivity) (by positivity)
    (by exact_mod_cast a) (by exact_mod_cast L.scale) (by exact_mod_cast small) ?_ ?_
  · intro h hh hr
    have x := L.cover hh hr
    have le1 := L.fit
    by_cases c : n ≤ d-h
    · rw [min_eq_left c] at x
      apply (mul_le_mul_of_nonneg_left x (show 0 ≤ (d:ℝ)-h by
        have e : (h:ℝ) < d := by exact_mod_cast hh
        linarith)).trans
      have cp := L.cp
      linarith only [show (0:ℝ) ≤ h*C*(bin B h).card by positivity]
    · rw [min_eq_right (by omega : d-h ≤ n),Nat.cast_sub hh.le] at x
      have le : (n:ℝ) ≤ d := by exact_mod_cast le1
      have y : (h:ℝ) < d := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α:=ℝ) d),
        mul_le_mul_of_nonneg_left le (sub_nonneg.mpr y.le)]
  · intro h hh hr
    obtain ⟨hl,ht,div,x,fit⟩ := L.rare h hr
    apply Filters.rare_bound' (p:=p) (d:=d) (av h hh) hn hu b a hl (by omega)
      div hd (by positivity) L.cp fit
    intro k klt hk _ hi
    have no : k ∉ R := fun mem => hk (L.rare k mem).2.2.1
    have y := L.cover klt no
    rw [min_eq_left (by omega : n ≤ d-k)] at y
    exact y

theorem Layout.lower (L : Layout A B d M p n Q C K J R)
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (au : Attained A d δ u) :
    (d:ℝ)^2 ≤ K*p*M*total d u := by
  have x := L.mlo
  have y := L.plo
  refine numerator hn hu au J L.kp (by exact_mod_cast (show 0 < p by omega))
    (by exact_mod_cast (show 0 < M by omega)) L.many ?_
  intro h hh
  obtain ⟨a,b,c,e⟩ := L.special h hh
  exact ⟨a,b,c,by omega,by exact_mod_cast (show (bin A h).card ≤ M by omega)⟩

/-- Finite comparison before division. Only geometric data and the precise
    variational model occur in the hypotheses. -/
theorem Layout.cubic (L : Layout A B d M p n Q C K J R)
    (hn : 0 ≤ δ) (hu : δ ≤ 1) (hd : δ*(M:ℝ)^2 ≤ 1)
    (au : Attained A d δ u) (av : Attained B d δ v) :
    (M:ℝ)^3 * total d v ≤ Dconst C*K*total d u := by
  have b := L.upper hn hu hd av
  have c := L.lower hn hu au
  have cp := L.cp
  have dp : 0 < Dconst C := by unfold Dconst; positivity
  have m := L.mlo
  have p0 := L.plo
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [L.scale,Nat.cast_mul,Nat.cast_pow] at b
  apply le_of_mul_le_mul_left _ (mul_pos hp hm)
  linarith only [b,mul_le_mul_of_nonneg_left c dp.le]

#print axioms multiples
#print axioms Layout.upper
#print axioms Layout.lower
#print axioms Layout.cubic
end Lower

