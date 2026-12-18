import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Binary
/-- T indexes available tests. Their values are the conditional probabilities
of deciding for hypothesis 0. The distinguished test always chooses 1. -/
structure Law (T : Type) where
  p : T → ℝ
  q : T → ℝ
  p0 : ∀ t, 0 ≤ p t
  q0 : ∀ t, 0 ≤ q t
  p1 : ∀ t, p t ≤ 1
  q1 : ∀ t, q t ≤ 1
  never : T
  never_p : p never = 0
  never_q : q never = 0

variable {S E : Type} (P : Law S) (Q : Law E)

/-- On the target space E indexes events, on the source S indexes [0,1] tests.
We allow every map E → S. This relaxation includes all pullbacks via Markov kernels. -/
noncomputable def tv (a b : E → ℝ) : ℝ := sSup (Set.range (fun e => |a e - b e|))
noncomputable def error (K : E → S) :=
  max (tv (P.p ∘ K) Q.p) (tv (P.q ∘ K) Q.q)
noncomputable def deficiency :=
  sInf (Set.range (fun K : E → S => error P Q K))

noncomputable def success (a : ℝ) (t : S) :=
  (a*P.p t + (1-P.q t))/(1+a)
noncomputable def best (a : ℝ) := sSup (Set.range (success P a))

lemma tv_point {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e ∧ a e ≤ 1)
    (hb : ∀ e, 0 ≤ b e ∧ b e ≤ 1) (e : E) : |a e-b e| ≤ tv a b := by
  unfold tv
  refine le_csSup ?_ ⟨e,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  simp only
  exact abs_le.mpr ⟨by linarith [(ha i).1,(hb i).2],by linarith [(ha i).2,(hb i).1]⟩

lemma test_errors (K : E → S) (e : E) :
    Q.p e - error P Q K ≤ P.p (K e) ∧ P.q (K e) ≤ Q.q e + error P Q K := by
  have h₀ : |P.p (K e) - Q.p e| ≤ error P Q K :=
    (tv_point (a:=P.p ∘ K) (b:=Q.p) (fun t => ⟨P.p0 _,P.p1 _⟩)
      (fun t => ⟨Q.p0 t,Q.p1 t⟩) e).trans (le_max_left _ _)
  have h₁ : |P.q (K e) - Q.q e| ≤ error P Q K :=
    (tv_point (a:=P.q ∘ K) (b:=Q.q) (fun t => ⟨P.q0 _,P.q1 _⟩)
      (fun t => ⟨Q.q0 t,Q.q1 t⟩) e).trans (le_max_right _ _)
  exact ⟨by linarith [(abs_le.mp h₀).1],by linarith [(abs_le.mp h₁).2]⟩

lemma le_deficiency {r : ℝ} (h : ∀ K : E → S, r ≤ error P Q K) :
    r ≤ deficiency P Q := by
  apply le_csInf (show (Set.range (fun K : E → S => error P Q K)).Nonempty from
    ⟨_,fun _ => P.never,rfl⟩)
  rintro _ ⟨K,rfl⟩
  exact h K

lemma success_le_best {a : ℝ} (ha : 0 ≤ a) (t : S) : success P a t ≤ best P a := by
  unfold best
  refine le_csSup ?_ ⟨t,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  unfold success
  rw [div_le_iff₀ (by positivity)]
  nlinarith [P.p1 i,P.q0 i]

/-- Source dominance plus one target event yields exactly the paper's margin.
The bound on deficiency also holds separately for each kernel. -/
theorem two_point {a : ℝ} (ha : 0 < a)
    (dom : ∀ t, a*P.p t ≤ P.q t) (e : E) (tail : Q.q e < a*Q.p e) :
    let gap := (a*Q.p e - Q.q e)/(1+a)
    0 < gap ∧ (∀ K, gap ≤ error P Q K) ∧ gap ≤ deficiency P Q ∧
    best P a = success P a P.never ∧ success P a P.never = 1/(1+a) ∧
    success Q a e = best P a + gap ∧ best P a + gap ≤ best Q a := by
  let gap := (a*Q.p e-Q.q e)/(1+a)
  have hg : 0 < gap := div_pos (sub_pos.mpr tail) (by positivity)
  have hk (K : E → S) : gap ≤ error P Q K := by
    rw [show gap = _ from rfl,div_le_iff₀ (by positivity)]
    obtain ⟨hp,hq⟩ := test_errors P Q K e
    nlinarith [dom (K e),mul_le_mul_of_nonneg_left hp ha.le]
  have he : success P a P.never = 1/(1+a) := by simp [success,P.never_p,P.never_q]
  have hs : best P a = success P a P.never := by
    refine le_antisymm ?_ (success_le_best P ha.le _)
    apply csSup_le (show (Set.range (success P a)).Nonempty from ⟨_,P.never,rfl⟩)
    rintro _ ⟨t,rfl⟩
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith [dom t]) (by positivity)
  have hq : success Q a e = best P a + gap := by
    rw [hs,he]
    unfold success gap
    ring
  exact ⟨hg,hk,le_deficiency _ _ hk,hs,he,hq,hq.ge.trans (success_le_best Q ha.le e)⟩

/-- The fixed-diagonal argument uses a different weight u and a source envelope. -/
theorem weighted {u bound : ℝ} (hu : 0 ≤ u) (h : ∀ t, P.p t-u*P.q t ≤ bound)
    (e : E) (he : bound < Q.p e-u*Q.q e) :
    0 < (Q.p e-u*Q.q e-bound)/(1+u) ∧
    (Q.p e-u*Q.q e-bound)/(1+u) ≤ deficiency P Q := by
  refine ⟨div_pos (sub_pos.mpr he) (by positivity),le_deficiency P Q ?_⟩
  intro K
  rw [div_le_iff₀ (by positivity)]
  obtain ⟨h₀,h₁⟩ := test_errors P Q K e
  nlinarith [h (K e),mul_le_mul_of_nonneg_left h₁ hu]

#print axioms two_point
#print axioms weighted
end Binary

