import Dual
open Finset Rectangle
noncomputable section
namespace Joint.Runs
variable {ι : Type} (U : Runs ι)

def plusEdge (i u : ℤ) : ℝ := (if u=i then 1 else 0) + (if u=i+1 then 1 else 0)
def grams (P : ι → Kernel) (C D : Kernel) :=
  ∑ i ∈ U.rect, dot (U.r i+1) (U.s i+1)
    (transport (U.r i) (U.s i) (P i) C D) (transport (U.r i) (U.s i) (P i) C D)

/-- Twice the variance on a symmetric quadratic form at lag-one
    correlation -(1-delta)/2, expanded in two innovation channels. -/
def variance2 (P : ι → Kernel) (δ : ℝ) :=
  (1-δ/2)^2 * U.cost P + (δ/2)^2 * U.grams P plusEdge plusEdge +
    (δ/2)*(1-δ/2) * (U.grams P edge plusEdge + U.grams P plusEdge edge)

lemma grams_nonneg (P : ι → Kernel) (C D : Kernel) : 0 ≤ U.grams P C D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

lemma variance_bound {δ v : ℝ} (hn : 0 ≤ δ) (hx : δ ≤ 1) (P : ι → Kernel)
    (hv : U.variance2 P δ ≤ 2*v) : U.cost P ≤ 8*v := by
  have h1 : (1:ℝ)/4 ≤ (1-δ/2)^2 := by nlinarith
  have h2 : 0 ≤ U.cost P := U.grams_nonneg P edge edge
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have h4 := mul_nonneg (sq_nonneg (δ/2)) (U.grams_nonneg P plusEdge plusEdge)
  have h5 := mul_nonneg (show 0 ≤ δ/2 * (1-δ/2) from
    mul_nonneg (by positivity) (by linarith))
    (add_nonneg (U.grams_nonneg P edge plusEdge) (U.grams_nonneg P plusEdge edge))
  unfold variance2 at hv
  linarith

def Pos (d : ℕ) := (range d).erase 0

lemma shifted {d k c : ℕ} (f : ℕ → ℝ) (nn : ∀ i ∈ Pos d, 0 ≤ f i)
    (hc : 1 ≤ c) (hk : k+c ≤ d) :
    ∑ i ∈ range k, f (i+c) ≤ ∑ i ∈ Pos d, f i := by
  have sub : (range k).image (fun i => i+c) ⊆ Pos d := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj
    simp only [Pos,mem_erase,mem_range]; omega
  have a := sum_le_sum_of_subset_of_nonneg sub (f:=f) (fun i hi _ => nn i hi)
  rw [sum_image (by intro i _ j _ eq; exact Nat.add_right_cancel eq)] at a
  exact a

lemma adjacent {d : ℕ} {v : ℕ → ℝ}
    (pv : ∀ i ∈ Pos d, 0 < v i)
    (obs : ∀ h ∈ Pos d, ∃ P : ι → Kernel, U.cost P ≤ 8*v h ∧
      ∀ i ∈ Pos d, U.lag P i = if i=h then 1/2 else 0)
    (i : ℕ) (hi : i+3 < d) :
    1 ≤ 3072*v (i+2) * (U.count (i+1) + U.count (i+2) + U.count (i+3)) := by
  have a : i+1 ∈ Pos d := by simp only [Pos,mem_erase,mem_range]; omega
  have b : i+2 ∈ Pos d := by simp only [Pos,mem_erase,mem_range]; omega
  have c : i+3 ∈ Pos d := by simp only [Pos,mem_erase,mem_range]; omega
  obtain ⟨P,hp,h⟩ := obs _ b
  have u := U.three_test P (i+1) (i+2) (i+3) (v (i+2))
    (by rw [h _ a,if_neg (by omega)]) (by rw [h _ b,if_pos rfl])
    (by rw [h _ c,if_neg (by omega)]) (pv _ b) hp
  have e : ∑ j ∈ U.rect, U.e j (i+1) (i+2) (i+3) ≤
      384*(U.count (i+1)+U.count (i+2)+U.count (i+3)) := by
    rw [← U.sum_mult, mul_sum]
    apply sum_le_sum
    intro j jm
    have p := (U.local_bound j jm (i+1) (i+2) (i+3) (by omega) (by omega)).2
    rw [show ((↑(i+3:ℕ):ℝ)-↑(i+1:ℕ)) = 2 by
      push_cast;ring] at p
    linarith
  linarith [mul_le_mul_of_nonneg_left e (pv _ b).le]


def wt (d i : ℕ) : ℝ := 2*((d:ℝ)-i)/(d:ℝ)^2

lemma wtFacts {d : ℕ} (hd : 8 ≤ d) (i : ℕ) (hi : i ∈ Pos d) :
    (i:ℝ) ≤ d ∧ 0 ≤ wt d i ∧ wt d i ≤ 2/(d:ℝ) := by
  simp only [Pos,mem_erase,mem_range] at hi
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have w : (i:ℝ) < d := by exact_mod_cast hi.2
  unfold wt
  refine ⟨w.le, div_nonneg (by linarith) (sq_nonneg _), ?_⟩
  rw [div_le_div_iff₀ (by positivity) dp]
  linarith [mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) i)]

lemma amortize {X V Q : ℝ} (hx : 0 < X) (h : 1 ≤ 3072*V*X) :
    24*Q ≤ X + 442368*Q^2*V := by
  apply le_of_mul_le_mul_left _ hx
  linarith [sq_nonneg (X-12*Q),mul_le_mul_of_nonneg_left h (sq_nonneg (12*Q))]

/-- A finite floor obtained directly from adjacent tests. No Fourier bound. -/
theorem adj_floor {d : ℕ} {Q B : ℝ} {v : ℕ → ℝ} (hd : 8 ≤ d)
    (q : 1 ≤ Q) (budget : ∑ i ∈ Pos d, U.count i ≤ Q*d)
    (cnt : ∀ i ∈ Pos d, 1 ≤ U.count i)
    (pv : ∀ i ∈ Pos d, 0 < v i)
    (obs : ∀ h ∈ Pos d, ∃ P : ι → Kernel, U.cost P ≤ 8*v h ∧
      ∀ i ∈ Pos d, U.lag P i = if i=h then 1/2 else 0)
    (den : ∑ i ∈ Pos d, wt d i * v i ≤ B) : 1 ≤ 147456*Q*B := by
  let k := d/2-1
  have hN : ∀ i ∈ Pos d, 0 ≤ U.count i := fun i hi => le_trans zero_le_one (cnt i hi)
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have qp : 0 < Q := by linarith
  have s1 := (shifted (k:=k) (c:=1) U.count hN (by decide) (by unfold k; omega)).trans budget
  have s2 := (shifted (k:=k) (c:=2) U.count hN (by decide) (by unfold k; omega)).trans budget
  have s3 := (shifted (k:=k) (c:=3) U.count hN (by decide) (by unfold k; omega)).trans budget
  have s4 : ∑ i ∈ range k, v (i+2) ≤ (d:ℝ)*B := by
    have nn : ∀ i ∈ Pos d, 0 ≤ wt d i * v i := fun i hi =>
      mul_nonneg (wtFacts hd i hi).2.1 (pv i hi).le
    have e := (shifted (k:=k) (c:=2) _ nn (by decide) (by unfold k; omega)).trans den
    apply le_trans _ (mul_le_mul_of_nonneg_left e dp.le)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have y : 2*((i+2:ℕ):ℝ) ≤ d := by exact_mod_cast (show 2*(i+2) ≤ d by unfold k at hi; omega)
    have p := pv (i+2) (by simp only [Pos,mem_erase,mem_range]; unfold k at hi; omega)
    have dw : 1 ≤ (d:ℝ) * wt d (i+2) := by
      unfold wt
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left y dp.le]
    linarith [mul_le_mul_of_nonneg_right dw p.le]
  have sum := sum_le_sum (s:=range k) (f:=fun _ => 24*Q)
      (g:=fun i => U.count (i+1)+U.count (i+2)+U.count (i+3)+442368*Q^2*v (i+2))
      (by
        intro i hi
        rw [mem_range] at hi
        have j : i+3 < d := by unfold k at hi; omega
        refine amortize ?_ (U.adjacent pv obs i j)
        have a := cnt (i+1) (by simp only [Pos,mem_erase,mem_range]; omega)
        have b := cnt (i+2) (by simp only [Pos,mem_erase,mem_range]; omega)
        have c := cnt (i+3) (by simp only [Pos,mem_erase,mem_range]; omega)
        linarith)
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at sum
  have dk : (d:ℝ) ≤ 4*k := by exact_mod_cast (show d ≤ 4*k by unfold k; omega)
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)*Q by positivity)
  linarith [mul_le_mul_of_nonneg_left s4 (sq_nonneg Q),mul_le_mul_of_nonneg_right dk qp.le]


/-- Uniform finite-dimensional upper estimate in the variational model.
  The numerator uses the uniform weighting envelope, and the denominator
  needs a feasible matrix for each positive lag with variance at most v.
  No hypothesis on individual triples, inverse powers, or binned sums. -/
theorem finite_ma {d : ℕ} {A B Q δ : ℝ} {v : ℕ → ℝ}
    (hd : 8 ≤ d) (q : 1 ≤ Q) (qd : Q ≤ d) (hn : 0 ≤ δ) (hx : δ ≤ 1)
    (cnt : ∀ i ∈ Pos d, 1 ≤ U.count i ∧ U.count i ≤ d)
    (budget : ∑ i ∈ Pos d, U.count i ≤ Q*d)
    (pv : ∀ i ∈ Pos d, 0 < v i)
    (obs : ∀ h ∈ Pos d, ∃ P : ι → Kernel, U.variance2 P δ ≤ 2*v h ∧
      ∀ i ∈ Pos d, U.lag P i = if i=h then 1/2 else 0)
    (pa : 0 ≤ A) (pb : 0 < B)
    (num : A ≤ 8*(1/(d:ℝ) + ∑ i ∈ Pos d, wt d i / U.count i))
    (den : ∑ i ∈ Pos d, wt d i * v i ≤ B) :
    (A/B)^5 ≤ (24576*(8*(1728*48+198)))^5 * 32^3 * Q^3 := by
  have witness : ∀ h ∈ Pos d, ∃ P : ι → Kernel, U.cost P ≤ 8*v h ∧
      ∀ i ∈ Pos d, U.lag P i = if i=h then 1/2 else 0 := by
    intro h hh
    obtain ⟨P,a,b⟩ := obs h hh
    exact ⟨P,U.variance_bound hn hx P a,b⟩
  have fl := U.adj_floor hd q budget (fun i hi => (cnt i hi).1) pv witness den
  have lb : 1 ≤ 6*Q*(24576*B) := by linarith
  have e := U.joint_power (fun i hi => ⟨(wtFacts hd i hi).1,(cnt i hi).1,(cnt i hi).2,
    pv i hi, (wtFacts hd i hi).2⟩) witness q qd pa (by positivity) lb num
      (den.trans (by linarith))
  have eq : A/B = 24576*(A/(24576*B)) := by field_simp; ring
  rw [eq,mul_pow]
  apply (mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 24576^5 by positivity)).trans
  apply le_of_eq
  ring

#print axioms variance_bound
#print axioms adjacent
#print axioms adj_floor
#print axioms finite_ma
end Joint.Runs
