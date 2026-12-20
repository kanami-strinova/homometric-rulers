import GaussianUpper
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}

abbrev Coord (k r : ℕ) := ↥(rows (Vec k r)) × Vec k r
def vertices (t : ℝ) (a : Mat k r) (i : Coord k r) := target t a i.1.val i.2

lemma sq_dim {j : ℕ} (h : 4 ≤ j) : j * j ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j h ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul h h]

lemma vertex_norm (t : ℝ) (a : Mat k r) :
    norm (vertices t a) ≤ dim k r * (t*delta (dim k r) (2^r))^2 := by
  let b := t*delta (dim k r) (2^r)
  let d := dim k r
  have dp : 0 < d := by unfold d dim;positivity
  have dc : (Fintype.card (Vec k r) : ℝ) = d := by rw [sizeVec];simp [d,dim]
  have row (u : ↥(rows (Vec k r))) : ∑ y, vertices t a (u,y)^2 ≤ b^2 := by
    have e (y : Vec k r) : vertices t a (u,y)^2 =
        (if act a u.val = y then b^2*(1-2*(1/d)) else 0) + b^2*(1/d)^2 := by
      change (b*((if act a u.val = y then 1 else 0)-1/d))^2 = _
      split <;> ring
    simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
      nsmul_eq_mul,dc]
    have p : d*(1/d)^2 = 1/d := by field_simp;ring
    linarith only [congrArg (fun z => b^2*z) p,
      mul_nonneg (sq_nonneg b) (show 0 ≤ 1/d by positivity)]
  rw [norm,Fintype.sum_prod_type]
  refine (sum_le_sum (fun u _ => row u)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  change P (Vec k r)*b^2 ≤ d*b^2
  rw [row_count]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sq_nonneg b)

lemma amp {d q t : ℝ} (hq : 4 ≤ q) (hd : 16*q ≤ d) (ht : 0 < t)
    (he : t^2*q = d-2) :
    0 ≤ t*delta d q ∧ d*(t*delta d q)^2 ≤ 4*q ∧ t*delta d q ≤ 1/2 := by
  have qp : 0 < q := by linarith
  have dp : 0 < d := by linarith
  have sqt : t^2 = (d-2)/q := (eq_div_iff qp.ne').mpr he
  obtain ⟨lo,hi⟩ := gap_bounds d q hq hd
  have gp : 0 < delta d q := lt_of_lt_of_le (by positivity) lo
  have upper : (t*delta d q)^2 ≤ 4*q/d := by
    rw [mul_pow,sqt]
    calc
      _ ≤ (d/q)*(2*q/d)^2 :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) qp.le)
          (pow_le_pow_left₀ gp.le hi 2) (sq_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  refine ⟨mul_nonneg ht.le gp.le,by rw [mul_comm];exact (le_div_iff₀ dp).mp upper,?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  exact upper.trans ((div_le_iff₀ dp).mpr (by linarith))

#print axioms vertex_norm
#print axioms amp
end LinearCode.Gauss
