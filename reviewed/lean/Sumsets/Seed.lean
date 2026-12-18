import Assemble

namespace Sumsets
open Finset
def xp : Finset ℤ := {0,1,3,6,13,20,27,34}
def yp : Finset ℤ := {0,1,5,9,16,23,30,37}
def zp : Finset ℤ := {0,1,2,3,4,5,6}

set_option maxHeartbeats 4000000 in
theorem seedPlus : Cover xp yp 41 ∧ Cover xp zp 41 ∧ Cover yp zp 41 := by
  decide +kernel

theorem positive_bound (k : ℕ) (hk : 24 ≤ k) :
    Good true k (41*((k/8-1)*(k/8-1))) := by
  let t := k/8-1
  have hx : xp.card = 8 := by decide
  have hy : yp.card = 8 := by decide
  have hz : zp.card = 7 := by decide
  exact liftAll (t:=t) (by omega)
    (by unfold Sign; decide) (by unfold Sign; decide) (by unfold Sign; decide)
    (by decide) (by decide) seedPlus.1 seedPlus.2.1 seedPlus.2.2
    (by rw [hx]; omega) (by rw [hy]; omega) (by rw [hz]; omega)

def xn : Finset ℤ := {0,1,4}
def yn : Finset ℤ := {0,1,2}
def zn : Finset ℤ := {0,2,5}

theorem seedSigned : Cover xn yn 7 ∧ Cover xn zn 7 ∧ Cover yn zn 8 := by decide +kernel

theorem signed_bound (k : ℕ) (hk : 11 ≤ k) :
    Good false k (7*((2*((k-5)/6))*(2*((k-5)/6)))) := by
  let t := 2*((k-5)/6)
  let p : ℤ := (↑t : ℤ)*↑((k-5)/6)
  have hp : p+p = (↑(t*t : ℕ) : ℤ) := by unfold p t; push_cast; ring
  have hx : xn.card = 3 := by decide
  have hy : yn.card = 3 := by decide
  have hz : zn.card = 3 := by decide
  exact liftSigned (t:=t) (by omega) p hp seedSigned.1 seedSigned.2.1 seedSigned.2.2
    (by rw [hx]; omega) (by rw [hy]; omega) (by rw [hz]; omega)

#print axioms positive_bound
#print axioms signed_bound
end Sumsets
