import RowCov
open Finset
noncomputable section
namespace RowCov

variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq V] [Zero V]

/-- The same covariance on each pair of distinct nonzero columns
    and a deterministic row sum force all the diagonal entries.
    The negative coefficient is retained until the final bound. -/
theorem exchange_cap (T : B → V → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hp : 1 < ((univ.erase (0:V)).card:ℝ))
    (h0 : ∀ b, T b 0 = 0) (hs : ∀ b, ∑ y, T b y = 0)
    (diag : ∀ y, ∑ b, (T b y)^2 ≤ q)
    (off : ∀ u v w z : V, u ≠ 0 → v ≠ 0 → w ≠ 0 → z ≠ 0 → u ≠ v → w ≠ z →
       (∑ b, T b u*T b v) = ∑ b, T b w*T b z)
    (x : V → ℝ) :
    (((univ.erase (0:V)).card:ℝ)-1) * (∑ b, (∑ y, T b y*x y)^2) ≤
      ((univ.erase (0:V)).card:ℝ)*q*energy univ x := by
  let I := univ.erase (0:V)
  let P := (I.card:ℝ)
  let D : Matrix V := fun u v => ∑ b, T b u * T b v
  have p : 1 < P := hp
  have cardI : 1 < I.card := by exact_mod_cast hp
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp cardI
  let c := D i j
  have same (u v : V) (hu : u ∈ I) (hv : v ∈ I) (ne : u ≠ v) :
      D u v = c :=
    off u v i j (mem_erase.mp hu).1 (mem_erase.mp hv).1
      (mem_erase.mp hi).1 (mem_erase.mp hj).1 ne ij
  have zeros (u : V) : (∑ v ∈ I, D u v) = 0 := by
    unfold D
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro b _
    have hz := add_sum_erase univ (T b) (mem_univ (0:V))
    rw [h0,zero_add,hs] at hz
    rw [←mul_sum,hz,mul_zero]
  have value (u : V) (hu : u ∈ I) : D u u = -(P-1)*c := by
    have h := add_sum_erase I (D u) hu
    have e : (∑ v ∈ I.erase u, D u v) = ∑ _v ∈ I.erase u, c :=
      sum_congr rfl fun v hv => same _ _ hu (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    rw [e,zeros,sum_const,nsmul_eq_mul,card_erase_of_mem hu,Nat.cast_sub
      (Nat.le_of_lt cardI),Nat.cast_one] at h
    unfold P
    linarith
  have hh : 0 ≤ -(P-1)*c ∧ -(P-1)*c ≤ q := by
    rw [←value i hi]
    simp only [D,←sq]
    exact ⟨sum_nonneg fun b _ => sq_nonneg _,diag i⟩
  have sign : c ≤ 0 := by
    apply le_of_not_gt
    intro cp
    exact not_le.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr p)) cp) hh.1
  have rep (u v : V) (hu : u ∈ I) (hv : v ∈ I) :
      D u v * x u * x v = (if v = u then (-P*c) * (x u)^2 else 0) + c*x u*x v := by
    by_cases eq : v = u
    · subst v
      rw [value _ hu,if_pos rfl]
      ring
    · rw [same _ _ hu hv (Ne.symm eq),if_neg eq,zero_add]
  have form : bil I D x x = (-P*c)*energy I x + c*(∑ v ∈ I, x v)^2 := by
    unfold bil
    calc
      _ = ∑ u ∈ I, ∑ v ∈ I,
        ((if v = u then (-P*c) * (x u)^2 else 0) + c*x u*x v) :=
        sum_congr rfl fun u hu => sum_congr rfl fun v hv => rep _ _ hu hv
      _ = _ := by
        simp only [sum_add_distrib,sum_ite_eq',energy,mul_sum]
        simp [sq,mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
  have expand : (∑ b, (∑ y, T b y*x y)^2) = bil I D x x := by
    have cut (b : B) : (∑ y, T b y*x y) = ∑ y ∈ I, T b y*x y := by
      rw [←add_sum_erase univ _ (mem_univ (0:V)),h0,zero_mul,zero_add]
    simp only [cut,sq,mul_sum,sum_mul,bil,D]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro u _
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun b _ => by ring
  rw [expand,form]
  have ei : 0 ≤ energy I x := sum_nonneg fun _ _ => sq_nonneg _
  have eu : energy I x ≤ energy univ x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)
  have pp : 0 ≤ P := by linarith
  calc
    _ ≤ (P-1)*((-P*c)*energy I x) := by
      apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr p).le
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg sign (sq_nonneg _))
    _ = P * (-(P-1)*c) * energy I x := by ring
    _ ≤ P*q*energy I x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 pp) ei
    _ ≤ _ := mul_le_mul_of_nonneg_left eu (mul_nonneg pp hq)

end RowCov
#print axioms RowCov.exchange_cap
