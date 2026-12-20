import WickActual
import NormalBessel
open Finset Classical MeasureTheory
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss LinearCode.Gauss.Normal
variable {I J : Type} [Fintype I] {s : ℝ} {f : Fn I}
set_option maxHeartbeats 800000

def slice (I : Type) [Fintype I] (j : ℕ) : Finset (Idx I) :=
  (univ : Finset (Word I j)).image hist

lemma in_slice {a : Idx I} {j : ℕ} (h : a ∈ slice I j) : degree a = j := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  exact hist_degree w

lemma slice_disjoint (U : Finset ℕ) :
    (↑U : Set ℕ).PairwiseDisjoint (fun j => slice I (j+1)) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ hi hj => ne (Nat.succ.inj ((in_slice hi).symm.trans (in_slice hj)))

def projection (s : ℝ) (f : Fn I) (j : ℕ) (w : Word I j) :=
  coeffW (hist w) f / (j.factorial*s^j)

def expense (s : ℝ) (f : Fn I) (j : ℕ) :=
  (j.factorial:ℝ) * s^(2*j) * ∑ w, (projection s f j w)^2

theorem expense_as_sum (hs : 0 < s) (f : Fn I) (j : ℕ) :
    expense s f j = ∑ a ∈ slice I j, (coeffW a f)^2 / fac a := by
  let c := fun a => coeffW a f / fac a
  let S := slice I j
  have fil : S.filter (fun a => degree a = j) = S := filter_eq_self.mpr fun _ h => in_slice h
  have h := tensor_slice S c (fun a => coeffW a f) j
  rw [fil] at h
  refine Eq.trans ?_ (h.trans ?_)
  · unfold expense
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have hw : hist w ∈ S := mem_image_of_mem _ (mem_univ w)
    have pp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have fp := fac_pos (hist w)
    rw [tensor,if_pos hw,projection,Nat.mul_comm 2,pow_mul]
    unfold c
    field_simp
    ring
  · exact sum_congr rfl fun _ _ => by unfold c;ring

lemma shifted_integrable (hm : Measurable f) (hi : Integrable (fun x => (f x)^2) (law I))
    (v : ℝ) : Integrable (fun x => (f x-v)^2) (law I) := by
  refine ((hi.add (integrable_const (μ:=law I) (v^2))).const_mul (2:ℝ)).mono'
    (((hm.sub measurable_const).pow_const (2:ℕ)).aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x-v)),Pi.add_apply]
  nlinarith [sq_nonneg (f x + v)]

lemma positive_ne {j : ℕ} {a : Idx I} (ha : a ∈ slice I (j+1)) : a ≠ 0 := by
  intro h
  have p := in_slice ha
  simp [h,degree] at p

lemma bessel_fin (hs : 0 < s) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) (v : ℝ) (U : Finset ℕ) :
    (∑ j ∈ U, expense s f (j+1)) ≤ ∫ x, (f x-v)^2 ∂law I := by
  have r := actual_bessel (U.biUnion fun j => slice I (j+1)) (fun x => f x-v)
    (hm.sub measurable_const) (shifted_integrable hm hi v)
  rw [sum_biUnion (slice_disjoint U)] at r
  refine le_trans (le_of_eq ?_) r
  refine sum_congr rfl fun j _ => ?_
  rw [expense_as_sum hs]
  apply sum_congr rfl
  intro a ha
  have e := coeffW_sub 0 a (positive_ne ha) v hm hi
  simp only [unit_Wp,mul_one] at e
  change _ = (coeffW a (fun x => f x-v))^2 / fac a
  rw [e]

/-- All positive Hermite degrees in symmetric tensor coordinates.
    The same coefficient sequence works against every comparison target. -/
theorem bessel_series (hs : 0 < s) (hm : Measurable f)
    (hi : Integrable (fun x => (f x)^2) (law I)) (v : ℝ) :
    Summable (fun j : ℕ => expense s f (j+1)) ∧
    ∑' j : ℕ, expense s f (j+1) ≤ ∫ x, (f x-v)^2 ∂law I := by
  have nn : 0 ≤ (fun j : ℕ => expense s f (j+1)) := by
    intro j
    change (0:ℝ) ≤ expense s f (j+1)
    unfold expense
    positivity
  have u := summable_of_sum_le nn (bessel_fin hs hm hi v)
  exact ⟨u,u.tsum_le_of_sum_le (bessel_fin hs hm hi v)⟩

variable [Fintype J]
theorem vector_bessel_series (hs : 0 < s) (f : J → Fn I) (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (fun x => (f i x)^2) (law I)) (v : J → ℝ) :
    Summable (fun j : ℕ => ∑ i, expense s (f i) (j+1)) ∧
    ∑' j : ℕ, ∑ i, expense s (f i) (j+1) ≤ ∫ x, ∑ i, (f i x-v i)^2 ∂law I := by
  have b (i : J) := bessel_series hs (hm i) (hi i) (v i)
  have u : ∀ i ∈ univ, Summable (fun j : ℕ => expense s (f i) (j+1)) :=
    fun i _ => (b i).1
  refine ⟨summable_sum u,?_⟩
  rw [Summable.tsum_finsetSum u,integral_finset_sum _ (fun i _ => shifted_integrable (hm i) (hi i) (v i))]
  exact sum_le_sum fun i _ => (b i).2

#print axioms expense_as_sum
#print axioms bessel_series
#print axioms vector_bessel_series
end PriorCheck.Wick