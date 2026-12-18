import Moments
import RowCov
open Finset
noncomputable section
namespace LinearCode.Law
variable {V B : Type} [Zero V] [Fintype V] [DecidableEq V] [Fintype B]

/-- Unnormalised cross-covariance of two one-hot rows. -/
def crossBlock (F : B → V → V) (u v : V) : RowCov.Matrix V :=
  fun i j => ∑ b, D F b u i * D F b v j

omit [Zero V] [Fintype V] in
lemma D_transport {F : B → V → V} {u v : V} {e : B ≃ B}
    (h : ∀ b, F (e b) u = F b v) (b : B) (i : V) :
    D F (e b) u i = D F b v i := by
  have a (z : B) : H F (e z) u i = H F z v i := by simp [H,h]
  have same : ∑ z, H F z u i = ∑ z, H F z v i := by
    rw [← Equiv.sum_comp e (fun z => H F z u i)]
    simp only [a]
  simp only [D,mean,a,same]

omit [Zero V] [Fintype V] in
lemma cross_equal {F : B → V → V} {u v w z : V} {e : B ≃ B}
    (h : ∀ b, F (e b) u = F b w) (h' : ∀ b, F (e b) v = F b z) :
    crossBlock F u v = crossBlock F w z := by
  funext i j
  unfold crossBlock
  rw [← Equiv.sum_comp e (fun b => D F b u i * D F b v j)]
  simp only [D_transport h,D_transport h']

theorem two_blocks (F : B → V → V) (hp : 1 < P V) (symm : PairSymm F) :
    ∃ u ∈ rows V, ∃ v ∈ rows V, u ≠ v ∧ ∀ i ∈ rows V, ∀ j ∈ rows V,
      crossBlock F i j = if i = j then crossBlock F u u else crossBlock F u v := by
  have sz : 1 < (rows V).card := by exact_mod_cast hp
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp sz
  refine ⟨u,hu,v,hv,ne,?_⟩
  intro i hi j hj
  obtain ⟨k,hk,nk⟩ := exists_mem_ne sz i
  by_cases eq : i = j
  · subst j
    obtain ⟨p,_,pi,_,⟨e,he⟩,_⟩ := symm i k u v (mem_erase.mp hi).1
      (mem_erase.mp hk).1 (mem_erase.mp hu).1 (mem_erase.mp hv).1 nk.symm ne
    have h (b : B) : F (e b) i = F b u := by rw [he,pi]
    rw [if_pos rfl]
    exact cross_equal h h
  · obtain ⟨p,_,pi,pj,⟨e,he⟩,_⟩ := symm i j u v (mem_erase.mp hi).1
      (mem_erase.mp hj).1 (mem_erase.mp hu).1 (mem_erase.mp hv).1 eq ne
    rw [if_neg eq]
    exact cross_equal (e := e) (fun b => by rw [he,pi]) (fun b => by rw [he,pj])

omit [Zero V] in
theorem cross_bil (F : B → V → V) (u v : V) (x y : V → ℝ) :
    RowCov.bil univ (crossBlock F u v) x y =
      ∑ b, (∑ i, D F b u i * x i) * (∑ j, D F b v j * y j) := by
  simp only [RowCov.bil,crossBlock,sum_mul,mul_sum]
  conv_lhs =>
    arg 2;ext i;rw [sum_comm]
  rw [sum_comm]
  conv_rhs => arg 2;ext b;rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem block_moment (F : B → V → V) (C E : RowCov.Matrix V)
    (same : ∀ i ∈ rows V, ∀ j ∈ rows V, crossBlock F i j = if i=j then C else E)
    (x : V → V → ℝ) :
    RowCov.block univ (rows V) C E x =
      ∑ b, (∑ u ∈ rows V, ∑ y, D F b u y * x u y)^2 := by
  let Z := fun b u => ∑ y, D F b u y * x u y
  have z (b : B) : (∑ u ∈ rows V, Z b u)^2 =
      ∑ u ∈ rows V, ∑ v ∈ rows V, Z b u * Z b v := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  change _ = ∑ b, (∑ u ∈ rows V, Z b u)^2
  simp only [z]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← same i hi j hj,cross_bil]
  
theorem constant_moment (F : B → V → V) (C E : RowCov.Matrix V)
    (same : ∀ i ∈ rows V, ∀ j ∈ rows V, crossBlock F i j = if i=j then C else E)
    (x : V → ℝ) :
    (∑ b, (∑ y, T F b y * x y)^2) =
      P V * (RowCov.bil univ C x x + (P V - 1) * RowCov.bil univ E x x) := by
  have trans (b : B) : ∑ y, T F b y * x y = ∑ u ∈ rows V, ∑ y, D F b u y * x y := by
    simp only [T,sum_mul];rw [sum_comm]
  simp only [trans]
  rw [← block_moment F C E same (fun _ => x)]
  have row (i : V) (hi : i ∈ rows V) :
      (∑ j ∈ rows V, RowCov.bil univ (if i = j then C else E) x x) =
        RowCov.bil univ C x x + (P V - 1) * RowCov.bil univ E x x := by
    have item (j : V) : RowCov.bil univ (if i = j then C else E) x x =
        (if i = j then RowCov.bil univ C x x - RowCov.bil univ E x x else 0)
        + RowCov.bil univ E x x := by by_cases e : i = j <;> simp [e]
    simp only [item,sum_add_distrib,sum_ite_eq,if_pos hi,sum_const,nsmul_eq_mul,P]
    ring
  unfold RowCov.block
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul]

theorem bridge (F : B → V → V) (q : ℝ) (hp : 1 < P V) (symm : PairSymm F)
    (diag : ∀ u ∈ rows V, ∀ x : V → ℝ, P V * (∑ b, (∑ y, D F b u y*x y)^2)
      ≤ q*RowCov.energy univ x)
    (cap : ∀ x : V → ℝ, (P V-1) * (∑ b, (∑ y, T F b y*x y)^2)
      ≤ P V*q*RowCov.energy univ x) (x : V → V → ℝ) :
    (P V - 1) * (∑ b, (∑ u ∈ rows V, ∑ y, D F b u y * x u y)^2) ≤
      q * ∑ u ∈ rows V, RowCov.energy univ (x u) := by
  obtain ⟨u,hu,v,_,_,same⟩ := two_blocks F hp symm
  let C := crossBlock F u u
  let E := crossBlock F u v
  have pos : 0 < P V := by linarith
  rw [← block_moment F C E same]
  refine RowCov.contraction univ (rows V) C E (P V) q rfl hp ?_ ?_ ?_ x
  · intro y
    unfold C
    rw [cross_bil]
    simpa only [sq] using diag u hu y
  · intro y
    apply nonneg_of_mul_nonneg_right _ pos
    rw [← constant_moment F C E same y]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  · intro y
    have h := cap y
    rw [constant_moment F C E same] at h
    apply le_of_mul_le_mul_left _ pos
    linarith only [h]

#print axioms two_blocks
#print axioms cross_bil
#print axioms block_moment
#print axioms constant_moment
#print axioms bridge
end LinearCode.Law
