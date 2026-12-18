import Transition
open Finset Lower DirectPair SectionsMA
noncomputable section
namespace MAExtra
variable {d : ℕ} {Q δ : ℝ} {A B : Finset ℤ} {u v : ℕ → ℝ}

/-- A user may choose either sign for the MA(1) correlation. -/
def model (δ : ℝ) (sign : Bool) := if sign then 2-δ else δ

lemma normalize (sign : Bool) :
    Information A d (model δ sign) u ↔ Information A d δ u := by
  cases sign
  · exact Iff.rfl
  change Information A d (2-δ) u ↔ _
  refine ⟨fun h => ?_,information_sign⟩
  simpa using information_sign h

theorem available (hn : 0 ≤ δ) (hu : δ ≤ 1) (hd : 0 < d)
    (sp : Span A ((d:ℤ)-1)) (co : Complete A d) :
    ∃ r : ℝ, 0 < r ∧ ∀ sign, (∃ u, Information A d (model δ sign) u) ∧
      ∀ u, Information A d (model δ sign) u → total d u = r := by
  obtain ⟨u,au,_,pu⟩ := attained hn hu hd co
  refine ⟨total d u,pu,fun sign => ⟨⟨u,(normalize sign).mpr (information hn hu sp co au)⟩,?_⟩⟩
  intro v info
  have av := attained_of_info hn hu sp ((normalize sign).mp info)
  refine sum_congr rfl fun i hi => ?_
  rw [Lower.unique (av i (mem_range.mp hi)) (au i (mem_range.mp hi))]

def values (d : ℕ) (Q δ : ℝ) (sign : Bool) : Set ℝ :=
  {r | ∃ A B u v, Valid A B d Q ∧ Information A d (model δ sign) u ∧
     Information B d (model δ sign) v ∧ r = total d u / total d v}

theorem global_ratio :
    ∃ Q₀ C L : ℝ, 1 ≤ Q₀ ∧ 0 < C ∧ 0 < L ∧
    ∀ (d : ℕ) (Q δ : ℝ), Q₀ ≤ Q → Q ≤ d → 0 ≤ δ → δ ≤ 1 →
    (∀ A B, Valid A B d Q → ∀ sign, ∃ u v, Information A d (model δ sign) u ∧
       Information B d (model δ sign) v ∧ 0 < total d u ∧ 0 < total d v) ∧
    (∃ X, Scale Q δ X) ∧ ∀ X, Scale Q δ X → ∀ sign,
      (values d Q δ sign).Nonempty ∧ BddAbove (values d Q δ sign) ∧
      X^3 ≤ L * sSup (values d Q δ sign) ∧
      sSup (values d Q δ sign) ≤ C * X^3 := by
  obtain ⟨q,C,L,q1,cp,lp,main⟩ := sharp_transition
  refine ⟨q,C,L,q1,cp,lp,?_⟩
  intro d Q δ h b hn hu
  have hd : 0 < d := by exact_mod_cast (show (0:ℝ) < d from
    zero_lt_one.trans_le (q1.trans (h.trans b)))
  obtain ⟨e,both⟩ := main d Q δ h b hn hu
  refine ⟨?_,e,?_⟩
  · intro A B ok sign
    obtain ⟨_,a,hA⟩ := available hn hu hd ok.endA ok.completeA
    obtain ⟨_,b',hB⟩ := available hn hu hd ok.endB ok.completeB
    obtain ⟨u,u'⟩ := (hA sign).1
    obtain ⟨v,v'⟩ := (hB sign).1
    exact ⟨u,v,u',v',by rw [(hA sign).2 u u'];exact a,by rw [(hB sign).2 v v'];exact b'⟩
  intro X sc sign
  obtain ⟨upper,A,B,u,v,ok,low⟩ := both X sc
  have wt : total d u / total d v ∈ values d Q δ sign :=
    ⟨A,B,u,v,ok.1,(normalize sign).mpr ok.2.1,(normalize sign).mpr ok.2.2.1,rfl⟩
  have non : (values d Q δ sign).Nonempty := ⟨_,wt⟩
  have ub : ∀ r ∈ values d Q δ sign, r ≤ C*X^3 := by
    rintro _ ⟨R,S,f,g,a,i,j,rfl⟩
    obtain ⟨_,p,ht⟩ := available hn hu hd a.endB a.completeB
    have ii := (normalize sign).mp i
    have jj := (normalize sign).mp j
    exact upper R S f g ⟨a,ii,jj,information_sign ii,information_sign jj,
      by rw [(ht sign).2 g j];exact p⟩
  have bd : BddAbove (values d Q δ sign) := ⟨_,ub⟩
  exact ⟨non,bd,low.trans (mul_le_mul_of_nonneg_left (le_csSup bd wt) lp.le),csSup_le non ub⟩

#print axioms normalize
#print axioms available
#print axioms global_ratio
end MAExtra
