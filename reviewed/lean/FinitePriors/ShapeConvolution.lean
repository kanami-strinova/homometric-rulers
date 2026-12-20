import ShapePolynomial
import Mathlib.Data.Real.Archimedean
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

/-- Convergence in the epsilon definition, for the nonnegative summands
    used as norm majorants. -/
def SeriesLimit (f : ℕ → ℝ) (L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, |(∑ i ∈ range m, f i)-L| < ε

theorem limit_of_partial (f : ℕ → ℝ) (nn : ∀ k, 0 ≤ f k)
    (B : ℝ) (bd : ∀ d, (∑ k ∈ range d, f k) ≤ B) :
    ∃ L, L ≤ B ∧ SeriesLimit f L := by
  let g := fun d : ℕ => ∑ k ∈ range d, f k
  have upper : B ∈ upperBounds (Set.range g) := by
    rintro _ ⟨d,rfl⟩; exact bd d
  obtain ⟨L,hL⟩ := Real.exists_isLUB (Set.range_nonempty g) ⟨B,upper⟩
  refine ⟨L,hL.2 upper,?_⟩
  intro ε ep
  obtain ⟨_,⟨N,rfl⟩,low,_⟩ := hL.exists_between (sub_lt_self L ep)
  refine ⟨N,?_⟩
  intro m hm
  have high : g m ≤ L := hL.1 ⟨m,rfl⟩
  have grow : g N ≤ g m :=
    sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun k _ _ => nn k)
  change |g m-L| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr high)]
  linarith

variable {a b M : ℝ} {N : ℕ}

lemma factorial_exponential (hb : 8*b^2 ≤ (N:ℝ)) (l : ℕ) :
    (b^2)^l ≤ l.factorial * (2^N * (1/2:ℝ)^l)^2 := by
  have first : (8*b^2)^l ≤ l.factorial * (2:ℝ)^(N+l) :=
    (pow_le_pow_left₀ (by positivity) hb l).trans (factorial_bound N l)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℝ)^l)
  rw [←mul_pow]
  apply first.trans
  rw [pow_add,mul_pow,←pow_mul ((1/2):ℝ),Nat.mul_comm l 2,pow_mul]
  calc
    _ ≤ l.factorial * (((2:ℝ)^N)^2 * 2^l) := by
      gcongr
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    _ = _ := by
      rw [show (2:ℝ)^l = 8^l*((1/2:ℝ)^2)^l by rw [←mul_pow];norm_num]
      ring

theorem degree_bound (ha : a^2 ≤ (1/2:ℝ)^2) (hb : 8*b^2 ≤ (N:ℝ))
    (j l : ℕ) {w : ℝ} (h : l.factorial*w^2 ≤ (a^2)^j * (b^2)^l) :
    w ≤ 2^N * (1/2:ℝ)^(j+l) := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.factorial_pos l : 0 < (l.factorial:ℝ))
  apply h.trans
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ha j)
    (factorial_exponential hb l) (by positivity) (by positivity))
  rw [pow_add,←pow_mul,Nat.mul_comm 2 j,pow_mul]
  exact le_of_eq (by ring)

lemma weighted_geometric (d : ℕ) :
    (∑ k ∈ range d, ((k:ℝ)+1)*(1/2:ℝ)^k) + (2*d+4)*(1/2:ℝ)^d = 4 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ,pow_succ,Nat.cast_succ]
    linarith

theorem convolution (ha : a^2 ≤ (1/2:ℝ)^2) (hm : 0 ≤ M)
    (u : ℕ → ℕ → ℝ) (input : ∀ j l, l.factorial*(u j l)^2 ≤ (a^2)^j * (b^2)^l)
    (f : ℕ → ℝ) (output : ∀ k, |f k| ≤ M * ∑ j ∈ range (k+1), u j (k-j)) :
    ∃ L, SeriesLimit (fun k => |f k|) L := by
  obtain ⟨N,hb⟩ := exists_nat_ge (8*b^2)
  have each (k : ℕ) : |f k| ≤ M * 2^N * (((k:ℝ)+1)*(1/2:ℝ)^k) := by
    apply (output k).trans
    have bound := sum_le_card_nsmul (range (k+1)) (fun j => u j (k-j))
      ((2:ℝ)^N*(1/2:ℝ)^k) (fun j hj => by
        have e := degree_bound ha hb j (k-j) (input j (k-j))
        rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))] at e)
    rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
    exact (mul_le_mul_of_nonneg_left bound hm).trans_eq (by ring)
  have all (d : ℕ) : (∑ k ∈ range d, |f k|) ≤ M * 2^N * 4 := by
    apply le_trans (sum_le_sum (s:=range d) fun k _ => each k)
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity :
      (0:ℝ) ≤ (2*d+4)*(1/2:ℝ)^d)).trans_eq (weighted_geometric d)) (by positivity)
  obtain ⟨L,_,lim⟩ := limit_of_partial _ (fun k => abs_nonneg (f k)) _ all
  exact ⟨L,lim⟩

#print axioms limit_of_partial
#print axioms convolution
end PriorCheck.Shape
