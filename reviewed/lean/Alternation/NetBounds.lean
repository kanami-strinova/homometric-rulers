import Enlarge
import Mathlib.Data.Fintype.Prod
open Finset
noncomputable section
namespace Ranking.Thickening
variable {I : Type} [Fintype I]
abbrev Sq (I : Type) := Arr (I × I)

/-- Frobenius coordinates, including both off-diagonal entries. -/
def form (a : Sq I) (x y : Arr I) := ∑ p : I × I, x p.1 * a p * y p.2
def Bound (a : Sq I) (s : ℝ) :=
  ∀ x y, energy x ≤ 1 → energy y ≤ 1 → |form a x y| ≤ s

/-- For symmetric matrices the standard quadratic characterization of the
    operator norm gives this sharpness implication. It is a hypothesis
    here, so this module does not require an eigendecomposition. -/
def Sharp (a : Sq I) (s : ℝ) :=
  ∀ b : ℝ, (∀ x, energy x = 1 → |form a x x| ≤ b) → s ≤ b

def Net (N : Finset (Arr I)) : Prop :=
  (∀ y ∈ N, energy y = 1) ∧ (∀ x, energy x = 1 → ∃ y ∈ N, loss x y ≤ 1/16)

def slabs (S : Set (Sq I)) (N : Finset (Arr I)) :=
  {a ∈ S | ∀ y ∈ N, |form a y y| ≤ 1/2}

variable {a b : Sq I} {S K : Set (Sq I)} {N : Finset (Arr I)} {s t r : ℝ}

/-- The 1/4-net argument as a finite sum identity. -/
theorem net_bound (h : Net N) (ha : a ∈ slabs S N)
    (op : Bound a s) (sharp : Sharp a s) : s ≤ 1 := by
  have hs : s ≤ 1/2 + s/2 := by
    apply sharp
    intro x hx
    obtain ⟨y,hy,e⟩ := h.2 x hx
    let z := fun i => 4*(x i - y i)
    have ez : energy z ≤ 1 := by
      have eq : energy z = 16*loss x y := by
        simp only [energy,loss,z,mul_sum]
        exact sum_congr rfl fun j _ => by ring
      linarith
    have eq : 4*(form a x x - form a y y) = form a z x + form a y z := by
      simp only [form,z,←sum_sub_distrib,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    obtain ⟨l₁,u₁⟩ := abs_le.mp (op z x ez hx.le)
    obtain ⟨l₂,u₂⟩ := abs_le.mp (op y z (h.1 y hy).le ez)
    obtain ⟨l₃,u₃⟩ := abs_le.mp (ha.2 y hy)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem net_inside (h : Net N) (ha : a ∈ S) (op : Bound a (1/2)) :
    a ∈ slabs S N := ⟨ha,fun y hy => op y y (h.1 y hy).le (h.1 y hy).le⟩

theorem outer (h : Net N) (ht : 0 < t) (hr : t ≤ r/4)
    (spec : ∀ v ∈ S, ∃ d, Bound v d ∧ Sharp v d)
    (base : ∀ v ∈ K, Bound v (r/4))
    (hb : b ∈ enlarge K (slabs S N) t) : Bound b (r/2) := by
  obtain ⟨a,ha,c,hc,rfl⟩ := hb
  obtain ⟨d,op,sharp⟩ := spec c hc.1
  have h1 := net_bound h hc op sharp
  intro x y hx hy
  have eq : form (plus a t c) x y = form a x y + t*form c x y := by
    simp only [form,plus,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos ht]
  linarith only [base a ha x y hx hy,
    mul_le_mul_of_nonneg_left ((op x y hx hy).trans h1) ht.le,hr]

/-- Radius t/2 in the same ambient linear subspace S. -/
theorem inner (h : Net N) (ht : 0 < t)
    (closed : ∀ v ∈ S, ∀ u : ℝ, (fun j => u*v j) ∈ S)
    (zero : 0 ∈ K) (hb : b ∈ S) (op : Bound b (t/2)) :
    b ∈ enlarge K (slabs S N) t := by
  let c := fun j => t⁻¹*b j
  have cb : Bound c (1/2) := by
    intro x y hx hy
    have eq : form c x y = t⁻¹*form b x y := by
      simp only [form,c,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [eq,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
    linarith only [op x y hx hy]
  refine ⟨0,zero,c,net_inside h (closed b hb _) cb,?_⟩
  funext j
  change b j = 0 + t*(t⁻¹*b j)
  rw [zero_add,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]

#print axioms net_bound
#print axioms net_inside
#print axioms inner
#print axioms outer
end Ranking.Thickening
