import PlacementV4
import LowMask
import Filler

/- Uniform choice of all low data and of the coarse progression length.
   The two masks are genuine finite witnesses at the same rounded M.
   Assumptions about the high template are numerical bounds on its constants.
   This module does not assert that the completed rulers have a given risk. -/
open Finset
noncomputable section
namespace BudgetMask

def Auxiliary (D n : ℕ) (W : Finset ℕ) : Prop :=
  0 ∈ W ∧ (∀ x ∈ W, 5*x ≤ 4*n) ∧
    (∀ x ∈ W, ∀ y ∈ W, (y:ℤ) - x ∉ LowMask.forbidden D) ∧
    (∀ t : ℤ, 20*|t| ≤ 11*(n:ℤ) → t ∉ LowMask.forbidden D →
      n ≤ 5*LowMask.K*LowMask.diffs W t) ∧
    (∀ t : ℕ, 10*t ≤ 11*n →
      t+1 ≤ (48+2400*LowMask.K)*(LowMask.sums W 0 t + LowMask.sums W 3 t))

open Filler in
def Colours (D : ℕ) (R S : Finset (Coord D)) : Prop :=
  R ⊆ vertices D ∧ S ⊆ vertices D ∧
    Avoid R R (same D) ∧ Avoid S S (same D) ∧ Avoid R S (cross D) ∧
    (∀ j : Coord D, (∀ e ∈ cross D, ¬ Congr D (val j) e) → Many R S j) ∧
    ∀ a : Coord D, a.val ≠ 0 →
      ∃ f ∈ F D, ∃ g ∈ G, ∃ j : Coord D, val j = val a + f - g ∧ Many R S j

/-- Both low sums using the auxiliary mask have unique representations. -/
theorem auxiliary_direct {D n : ℕ} {W : Finset ℕ} (hw : Auxiliary D n W)
    {U : Finset ℤ} (hu : U = Filler.F D ∨ U = Filler.G)
    {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) {f g : ℤ} (hf : f ∈ U) (hg : g ∈ U)
    (eq : (x:ℤ) + f = (y:ℤ) + g) : x = y ∧ f = g := by
  by_cases h : f = g
  · exact ⟨by omega,h⟩
  have e := Filler.diff_mem hu hf hg h
  rw [show f-g=(y:ℤ)-x by omega] at e
  exact (hw.2.2.1 x hx y hy e).elim

def factor (τ V K t N₀ : ℤ) : ℤ :=
  τ*((t*N₀+1)^2+K*(t*N₀+1))+V+1

def Placed (τ V K t N₀ : ℤ) (n d : ℕ) : Prop :=
  ∀ v : ℤ, 0 ≤ v → v ≤ V*n →
    ∃ N q : ℤ, N₀ ≤ N ∧ 0 ≤ q ∧ N = t*q+1 ∧
      (τ*n)*(N^2+K*N) ≤ (d:ℤ)-1-v ∧
      (d:ℤ)-1-v < (τ*n)*(N^2+(K+2*t+1)*N) ∧
      (n:ℤ)*N^2 ≤ d ∧ (d:ℤ) ≤ (τ*(K+2*t+2)+V+1)*n*N^2

/-- One absolute threshold B on c*X serves all budgets and all placement
constants. The prescribed minimum N₀ is incorporated before choosing C.
Any additional fixed lower bound on M can be imposed by increasing B. -/
theorem simultaneous :
    ∃ B : ℕ, ∀ (τ V K t N₀ : ℤ), 1 ≤ τ → 0 ≤ K → 1 ≤ t → t^2+K*t < N₀ →
    ∀ (C c : ℝ), 1 ≤ C → (factor τ V K t N₀ : ℝ) ≤ C →
    0 < c → c ≤ 1 → 1200*C*c^5 ≤ 1 →
    ∀ (d : ℕ) (X δ Q : ℝ), 0 ≤ δ → δ*X^2 ≤ 1 → (B:ℝ) ≤ c*X →
      X^5 ≤ Q → Q ≤ d →
    ∃ M n : ℕ, 10 ∣ M ∧ 10 ≤ M ∧ (M:ℝ) ≤ c*X ∧ c*X < (M:ℝ)+10 ∧
      δ*(M:ℝ)^2 ≤ 1 ∧ n = 100*(6*M+6)*M^4 ∧ C*n ≤ Q ∧ Q ≤ d ∧
      (c*X)^3 ≤ 8*(M:ℝ)^3 ∧ Placed τ V K t N₀ n d ∧
      ∃ (W : Finset ℕ) (R S : Finset (Filler.Coord (6*M+6))),
        Auxiliary (6*M+6) n W ∧ Colours (6*M+6) R S := by
  obtain ⟨M₀,hm⟩ := LowMask.addendum_mask
  obtain ⟨D₀,hf⟩ := Filler.filler_exists
  refine ⟨M₀+D₀+20,?_⟩
  intro τ V K t N₀ hτ hK ht hN₀ C c hC hcst hc hc' hs d X δ Q hδ hdX hx hQ hd
  push_cast at hx
  have hb : 20 ≤ c*X := by linarith [Nat.cast_nonneg (α:=ℝ) M₀, Nat.cast_nonneg (α:=ℝ) D₀]
  obtain ⟨M,n,divM,hi,lo,up,sm,eq,hfit,hdim,pow⟩ :=
    PlacementV4.maBudget d X c C δ Q hc hc' hC hs hδ hdX hb hQ hd
  have both : M₀+D₀ ≤ M := by
    have p : (M₀:ℝ)+D₀ ≤ M := by linarith
    exact_mod_cast p
  have hn : 1 ≤ (n:ℤ) := by
    have p : 0 < M := by omega
    have q : 0 < n := by rw [eq]; positivity
    omega
  refine ⟨M,n,divM,hi,lo,up,sm,eq,hfit,hd,pow,?_,?_⟩
  · intro v hv hv'
    have y := (mul_le_mul_of_nonneg_right hcst (Nat.cast_nonneg (α:=ℝ) n)).trans hdim
    have bound : factor τ V K t N₀ * (n:ℤ) ≤ d := by exact_mod_cast y
    exact PlacementV4.uniformN n d v τ V K t N₀ hn hτ hv hv' hK ht hN₀ bound
  · obtain ⟨W,hw⟩ := hm M (by omega)
    obtain ⟨R,S,hs'⟩ := hf (6*M+6) (by omega)
    exact ⟨W,R,S,by rw [eq]; exact hw,hs'⟩

#print axioms auxiliary_direct
#print axioms simultaneous


/-- A placement request may be an arbitrary integer, with no side
condition involving t or K. Larger requests imply smaller ones. -/
lemma weaken {τ V K t N₀ N₁ : ℤ} {n d : ℕ} (h : N₀ ≤ N₁)
    (p : Placed τ V K t N₁ n d) : Placed τ V K t N₀ n d := by
  intro v hv hv'
  obtain ⟨N,q,hN,rest⟩ := p v hv hv'
  exact ⟨N,q,h.trans hN,rest⟩

/-- Explicit feasibility of the constants. The arbitrary bound C₀ can
absorb any additional fixed overhead. All constants, including the
threshold on X, are chosen before d, Q, δ and X. -/
theorem uniform_choice (τ V K t N₀ : ℤ) (hτ : 1 ≤ τ) (hV : 0 ≤ V)
    (hK : 0 ≤ K) (ht : 1 ≤ t) (C₀ : ℝ) :
    ∃ C c X₀ : ℝ, 1 ≤ C ∧ C₀ ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 1200*C*c^5 ≤ 1 ∧
      0 < X₀ ∧ ∀ (d : ℕ) (X δ Q : ℝ), 0 ≤ δ → δ*X^2 ≤ 1 → X₀ ≤ X →
      X^5 ≤ Q → Q ≤ d →
    ∃ M n : ℕ, 10 ∣ M ∧ 10 ≤ M ∧ (M:ℝ) ≤ c*X ∧ c*X < (M:ℝ)+10 ∧
      δ*(M:ℝ)^2 ≤ 1 ∧ n = 100*(6*M+6)*M^4 ∧ C*n ≤ Q ∧ Q ≤ d ∧
      (c*X)^3 ≤ 8*(M:ℝ)^3 ∧ Placed τ V K t N₀ n d ∧
      (∃ N q : ℤ, N₀ ≤ N ∧ 0 ≤ q ∧ N = t*q+1 ∧ (n:ℤ)*N^2 ≤ d) ∧
      ∃ (W : Finset ℕ) (R S : Finset (Filler.Coord (6*M+6))),
        Auxiliary (6*M+6) n W ∧ Colours (6*M+6) R S := by
  obtain ⟨B,select⟩ := simultaneous
  let N₁ := max N₀ (t^2+K*t+1)
  let C := max (max 1 C₀) (factor τ V K t N₁ : ℝ)
  let c := 1/(1200*C)
  have hC : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hi : C₀ ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hb : (factor τ V K t N₁ : ℝ) ≤ C := le_max_right ..
  have hp : 0 < 1200*C := by linarith
  have hc : 0 < c := one_div_pos.mpr hp
  have hc' : c ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hs : 1200*C*c^5 ≤ 1 := by
    have h : c^5 ≤ c := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left hc.le (pow_le_one₀ hc.le hc'))
    exact (mul_le_mul_of_nonneg_left h hp.le).trans (by
      unfold c
      rw [mul_one_div, div_self hp.ne'])
  refine ⟨C,c,((B:ℝ)+1)/c,hC,hi,hc,hc',hs,by positivity,?_⟩
  intro d X δ Q hδ hδX hX hQ hd
  have hx : (B:ℝ) ≤ c*X := by linarith [(div_le_iff₀ hc).mp hX]
  obtain ⟨M,n,divM,hM,lo,up,sm,eq,hfit,hq,pw,pl,ws⟩ :=
    select τ V K t N₁ hτ hK ht (by unfold N₁; omega)
      C c hC hb hc hc' hs d X δ Q hδ hδX hx hQ hd
  have place := weaken (le_max_left N₀ (t^2+K*t+1)) pl
  obtain ⟨N,q,hN,hq',he,_,_,hnd,_⟩ := place 0 le_rfl (by positivity)
  exact ⟨M,n,divM,hM,lo,up,sm,eq,hfit,hq,pw,place,⟨N,q,hN,hq',he,hnd⟩,ws⟩

#print axioms uniform_choice
end BudgetMask

