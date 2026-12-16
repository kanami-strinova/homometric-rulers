import Sectors
import OptimalRatio

open Finset DirectPair
noncomputable section
namespace Lower

/-- Remaining geometric construction, stated without covariance parameters,
    information, multiplicities at any lag or objective inequalities.
    This sufficient condition asks for a layout for any permitted masks. -/
def Build (Vmax K t N₀ : ℤ) (M₀ : ℕ) (H c k : ℝ) : Prop :=
  ∀ (d M n : ℕ), 10 ∣ M → 10 ≤ M → M₀ ≤ M → n = 100*(6*M+6)*M^4 →
    H*n ≤ d → BudgetMask.Placed 75600 Vmax K t N₀ n d →
    ∀ (mask : Finset ℕ) (R S : Finset (Filler.Coord (6*M+6))),
      BudgetMask.Auxiliary (6*M+6) n mask → BudgetMask.Colours (6*M+6) R S →
      ∃ (U V : Finset ℤ) (v : ℤ), Nonempty (Sectors U V v d M (6*M+6) n R S mask c k H)

variable {Vmax K t N₀ : ℤ} {M₀ : ℕ} {H c k : ℝ}

theorem from_sectors {U V : Finset ℤ} {v : ℤ} {d M n : ℕ}
    {R S : Finset (Filler.Coord (6*M+6))} {mask : Finset ℕ} {δ Q : ℝ}
    (T : Sectors U V v d M (6*M+6) n R S mask c k H)
    (big : 10 ≤ M) (ten : 10 ∣ M) (size : n=100*(6*M+6)*M^4)
    (aux : BudgetMask.Auxiliary (6*M+6) n mask) (co : BudgetMask.Colours (6*M+6) R S)
    (hq : H*n ≤ Q) (hd : Q ≤ d) (hn : 0 ≤ δ) (hu : δ ≤ 1) (fit : δ*(M:ℝ)^2 ≤ 1) :
    Witness d Q δ M (Dconst c*k) := by
  have good := DigitLink.good_colours big ten rfl co
  obtain ⟨J,R',L⟩ := (T.toAssembly good size aux co).layout good size hq hd
  exact finite_ratio L hn hu fit

/-- Strong scale form of the conditional lower estimate. In the application
X is the smaller of Q^(1/5) and δ^(-1/2), or just Q^(1/5) at δ=0.
The constants precede all dimensions, real budgets and MA parameters. -/
theorem full_range (hv : 0 ≤ Vmax) (hk : 0 ≤ K) (ht : 1 ≤ t)
    (build : Build Vmax K t N₀ M₀ H c k) :
    ∃ Q₀ L : ℝ, 0 < Q₀ ∧ 0 < L ∧
      ∀ (d : ℕ) (Q δ X : ℝ), Q₀ ≤ Q → Q ≤ d → 0 ≤ δ → δ ≤ 1 →
        0 ≤ X → δ*X^2 ≤ 1 → X^5 ≤ Q → Witness d Q δ X L := by
  obtain ⟨C,r,X₀,_,ch,rp,_,_,xp,sel⟩ :=
    BudgetMask.uniform_choice 75600 Vmax K t N₀ (by decide) hv hk ht H
  let Y := max X₀ (((M₀:ℝ)+10)/r)
  have yp : 0 < Y := lt_of_lt_of_le xp (le_max_left ..)
  let L := max (Y^3) (8*(Dconst c*k)/r^3)
  have lp : 0 < L := lt_of_lt_of_le (pow_pos yp 3) (le_max_left ..)
  have choose (d : ℕ) (Q δ X : ℝ) (hd : Q ≤ d) (hn : 0 ≤ δ) (hu : δ ≤ 1)
      (hy : Y ≤ X) (hx : δ*X^2 ≤ 1) (hQ : X^5 ≤ Q) :
      ∃ M : ℕ, (r*X)^3 ≤ 8*(M:ℝ)^3 ∧ Witness d Q δ M (Dconst c*k) := by
    obtain ⟨M,n,ten,big,_,u,fit,size,cap,_,cube,pl,_,mask,R,S,aux,co⟩ :=
      sel d X δ Q hn hx ((le_max_left ..).trans hy) hQ hd
    have mb : M₀ ≤ M := by
      have a := (div_le_iff₀ rp).mp (show ((M₀:ℝ)+10)/r ≤ X from (le_max_right ..).trans hy)
      exact_mod_cast (show (M₀:ℝ) ≤ M by linarith)
    have b := (mul_le_mul_of_nonneg_right ch (Nat.cast_nonneg (α:=ℝ) n)).trans cap
    obtain ⟨U,V,v,⟨T⟩⟩ := build d M n ten big mb size (b.trans hd) pl mask R S aux co
    exact ⟨M,cube,from_sectors T big ten size aux co b hd hn hu fit⟩
  refine ⟨Y^5,L,pow_pos yp _,lp,?_⟩
  intro d Q δ X hq hd hn hu x0 hx hQ
  by_cases hy : Y ≤ X
  · obtain ⟨M,cb,A,B,u,v,ok,au,av,au',av',pv,z⟩ := choose d Q δ X hd hn hu hy hx hQ
    refine ⟨A,B,u,v,ok,au,av,au',av',pv,?_⟩
    have dpos : 0 < d := by
      have a := (pow_pos yp 5).trans_le (hq.trans hd)
      exact_mod_cast a
    have ap : 0 < total d u := by
      have e (i : ℕ) (hi : i ∈ range d) : 0 < omegaW d i * u i :=
        mul_pos (w_bounds (mem_range.mp hi)).1 (optimal_pos hn hu (au i (mem_range.mp hi)))
      exact (e 0 (mem_range.mpr dpos)).trans_le
        (single_le_sum (fun i hi => (e i hi).le) (mem_range.mpr dpos))
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 8*(Dconst c*k)/r^3 ≤ L from
      le_max_right ..) (div_pos ap pv).le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos rp _)]
    linarith only [cb,z]
  · obtain ⟨_,_,A,B,u,v,ok,_⟩ := choose d Q 0 Y hd le_rfl (by norm_num)
      le_rfl (by simp) hq
    have dpos : 0 < d := by exact_mod_cast (pow_pos yp 5).trans_le (hq.trans hd)
    exact control ok hn hu dpos ((pow_le_pow_left₀ x0 (by linarith : X ≤ Y) 3).trans
      (le_max_left ..))

#print axioms from_sectors
#print axioms full_range
end Lower

