import Cap
import PowerRoot
open Finset Lower DirectPair SectionsMA
noncomputable section
namespace MAExtra

/-- X is positive and equals the smaller of the two critical lengths.
The zero spectral floor has no second cap. -/
def Scale (Q δ X : ℝ) : Prop :=
  0 < X ∧ X^5 ≤ Q ∧ δ*X^2 ≤ 1 ∧ (X^5=Q ∨ δ*X^2=1)

lemma scale_exists {Q δ : ℝ} (hq : 1 ≤ Q) (hn : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ X, Scale Q δ X := by
  have qp : 0 < Q := zero_lt_one.trans_le hq
  obtain ⟨a,ap,_,ae⟩ := root_unit (n:=5) (a:=1/Q) (by positivity)
    (by rw [div_le_iff₀ qp];linarith) (by decide)
  have qa : (1/a)^5 = Q := by rw [div_pow,one_pow,ae,one_div_one_div]
  by_cases h : δ*(1/a)^2 ≤ 1
  · exact ⟨1/a,by positivity,qa.le,h,.inl qa⟩
  have dp : 0 < δ := lt_of_le_of_ne hn (by intro z; rw [←z] at h; simp at h)
  obtain ⟨s,sp,_,sq⟩ := root_unit dp hu (by decide : 0 < 2)
  have e : δ*(1/s)^2 = 1 := by rw [←sq];field_simp
  have cmp : 1/s ≤ 1/a := by
    by_contra! bad
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1/a) bad.le 2) hn
    exact h (hh.trans e.le)
  exact ⟨1/s,by positivity,(pow_le_pow_left₀ (by positivity) cmp 5).trans qa.le,e.le,.inr e⟩

def U : ℝ := Cmax+32

lemma ratio_cap {Q δ X : ℝ} {A B : Finset ℤ} {d : ℕ} {u v : ℕ → ℝ}
    (hd : 8 ≤ d) (hq : 1 ≤ Q) (qd : Q ≤ d) (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (sc : Scale Q δ X) (p : FisherPair d Q δ A B u v) :
    total d u / total d v ≤ U * X^3 := by
  have uc : 32 ≤ U := le_add_of_nonneg_left (by unfold Cmax; positivity)
  have up : 0 < U := by linarith
  obtain ⟨xp,_,_,caseQ|caseδ⟩ := sc
  · have t := all_pairs hd hq qd hn hu p.1 p.2.1 p.2.2.1
    have c : Cmax ≤ U^5 := by
      calc
        Cmax ≤ U := le_add_of_nonneg_right (by norm_num)
        _ = U^1 := (pow_one _).symm
        _ ≤ U^5 := pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)
    by_contra! bad
    have lt := pow_lt_pow_left₀ bad (by positivity) (by decide : (5:ℕ) ≠ 0)
    have eq : (U * X^3)^5 = U^5 * Q^3 := by rw [←caseQ];ring
    rw [eq] at lt
    exact not_lt_of_ge (t.trans (mul_le_mul_of_nonneg_right c (by positivity))) lt
  · have sq : (1/X)^2 = δ := by field_simp; linarith
    have t := saturated (by positivity : 0 < 1/X) sq hu p.1 p.2.1 p.2.2.1
    have e : X^3 * (δ*(1/X)*total d u) = total d u := by
      rw [←sq]
      field_simp; ring
    have pos := p.2.2.2.2.2
    rw [div_le_iff₀ pos]
    linarith only [e,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ X^3),
      mul_le_mul_of_nonneg_right uc (by positivity : 0 ≤ X^3*total d v)]


/-- Uniform matching bounds for the MA(1) inverse-information ratio.
The covariance and information inverses, weights and designs are the same
on both sides. All constants are independent of dimension and floor. -/
theorem sharp_transition :
    ∃ Q₀ C L : ℝ, 1 ≤ Q₀ ∧ 0 < C ∧ 0 < L ∧
    ∀ (d : ℕ) (Q δ : ℝ), Q₀ ≤ Q → Q ≤ d → 0 ≤ δ → δ ≤ 1 →
      (∃ X, Scale Q δ X) ∧ ∀ X, Scale Q δ X →
        (∀ A B u v, FisherPair d Q δ A B u v →
          total d u / total d v ≤ C * X^3) ∧
        (∃ A B u v, FisherPair d Q δ A B u v ∧
          X^3 ≤ L * (total d u / total d v)) := by
  obtain ⟨q,L,_,lp,low⟩ := Lower.joint_lower
  refine ⟨max q 8,U,L,le_trans (by norm_num : (1:ℝ) ≤ 8) (le_max_right ..),
    by unfold U Cmax;positivity,lp,?_⟩
  intro d Q δ h qd hn hu
  have h8 : 8 ≤ Q := (le_max_right ..).trans h
  have hq : 1 ≤ Q := by linarith
  have hd : 8 ≤ d := by exact_mod_cast h8.trans qd
  refine ⟨scale_exists hq hn hu,?_⟩
  intro X sc
  exact ⟨fun _ _ _ _ ok => ratio_cap hd hq qd hn hu sc ok,
    low d Q δ X ((le_max_left ..).trans h) qd hn hu sc.1.le sc.2.2.1 sc.2.1⟩

#print axioms scale_exists
#print axioms ratio_cap
#print axioms sharp_transition
end MAExtra

