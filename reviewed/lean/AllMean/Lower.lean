import Root
import Bernoulli

namespace AllMean
open Finset
variable {s b n : ℕ} {q h : ℝ}

abbrev Estimate (s b n : ℕ) :=
  (Fin n → Fin s × Fin b → ℝ) → Fin s → Fin b → ℝ

noncomputable def realRisk (q h : ℝ) (pos : Signal s b) (est : Estimate s b n) :=
  risk q h pos (fun y => est (fun l p => value q h (y l p)))

noncomputable def target (h : ℝ) (pos : Signal s b) (p : Fin s × Fin b) :=
  if p.2=pos p.1 then h else 0

lemma support_le (h : ℝ) (pos : Signal s b) :
    (univ.filter (fun p => target h pos p ≠ 0)).card ≤ s := by
  let A := univ.image (fun i => (i,pos i))
  have hs : univ.filter (fun p => target h pos p ≠ 0) ⊆ A := by
    intro p hp
    have e : p.2 = pos p.1 := by
      by_contra h'
      exact (mem_filter.mp hp).2 (by simp [target,h'])
    exact mem_image.mpr ⟨p.1,mem_univ _,by simp [← e]⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

lemma center_is_mean (hq : 0 < q) (hq' : q < 1) (hh : q*h^2 ≤ 1-q)
    (pos : Signal s b) (p : Fin s × Fin b) :
    (∑ y, likelihood1 (fun r : Fin s × Fin b => prob q (pos r.1) r.2) y * value q h (y p))
      = target h pos p := by
  let v := fun r : Fin s × Fin b => prob q (pos r.1) r.2
  let f := fun r z => v r z * if r=p then value q h z else 1
  have hv : (∑ z, v p z * value q h z) = target h pos p := by
    have hm := (moments hq hq' hh (pos p.1) p.2).2.1
    unfold centered at hm
    simp_rw [mul_sub] at hm
    rw [sum_sub_distrib,←sum_mul,prob_total,one_mul] at hm
    exact sub_eq_zero.mp hm
  have eg (y : Fin s × Fin b → Bool) : likelihood1 v y * value q h (y p) = ∏ r, f r (y r) := by
    unfold f likelihood1
    rw [prod_mul_distrib]
    simp
  change ∑ y, likelihood1 v y * value q h (y p) = _
  simp_rw [eg]
  rw [← Fintype.prod_sum f,←mul_prod_erase _ _ (mem_univ p)]
  have hh' : ∏ r ∈ univ.erase p, ∑ z, f r z = 1 := by
    apply prod_eq_one
    intro r hr
    simpa [f,v,(mem_erase.mp hr).1] using prob_total q (pos r.1) r.2
  rw [hh',mul_one]
  simpa [f] using hv

lemma least_favorable (hq : 0 < q) (hq' : q < 1) (hb : 2 ≤ b)
    (he : (b:ℝ)*q^n=1) (h : ℝ) (est : Estimate s b n) :
    ∃ pos, (s:ℝ)*(h^2/4) ≤ realRisk q h pos est := by
  have hp : 0 < (b:ℝ) := by positivity
  let g : Obs s b n → Fin s → Fin b → ℝ :=
    fun y => est (fun l p => value q h (y l p))
  have hb' := bayes hq hq' hb he h g
  haveI : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  apply Classical.byContradiction
  intro hc
  have hu (pos : Signal s b) : risk q h pos g < (s:ℝ)*(h^2/4) :=
    lt_of_not_ge (fun hh => hc ⟨pos,hh⟩)
  have hle : (∑ pos : Signal s b, (1/(b:ℝ))^s * risk q h pos g) <
      ∑ _ : Signal s b, (1/(b:ℝ))^s * ((s:ℝ)*(h^2/4)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (hu i) (by positivity)
  have hl := hb'.trans_lt hle
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,←mul_assoc,←mul_pow,mul_one_div,div_self hp.ne',
    one_pow,one_mul] at hl
  exact lt_irrefl _ hl

/-- An explicit finite experiment. Every estimator receives n i.i.d. draws in dimension s*b.
The proof constructs the same q and h for all estimators and all block locations. -/
theorem finite_variance_lower (hn : 1 ≤ n) (hb : 2 ≤ b) (s : ℕ) :
    ∃ q h : ℝ, 0 < q ∧ q < 1 ∧ (b:ℝ)*q^n=1 ∧ 0<h ∧ q*h^2=1-q ∧
      (∀ pos : Signal s b,
        (∑ y : Obs s b n, obsLaw q pos y) = 1 ∧ (∀ y : Obs s b n, 0 ≤ obsLaw q pos y) ∧
        (univ.filter (fun p => target h pos p ≠ 0)).card ≤ s ∧
        (∀ p, 0 ≤ target h pos p) ∧
        (∀ p, (∑ y, likelihood1 (fun r : Fin s × Fin b => prob q (pos r.1) r.2) y *
          value q h (y p)) = target h pos p) ∧
        (∀ u : Fin s × Fin b → ℝ,
          (∑ y, likelihood1 (fun p : Fin s × Fin b => prob q (pos p.1) p.2) y *
            (∑ p, u p * (value q h (y p)-target h pos p))^2) ≤ ∑ p, (u p)^2)) ∧
      (∀ est : Estimate s b n, ∃ pos, (s:ℝ)*((1/q)-1)/4 ≤ realRisk q h pos est) := by
  obtain ⟨q,h,hq,hq',he,hh,hh'⟩ := parameters hn hb
  have hb' := hb
  refine ⟨q,h,hq,hq',he,hh,hh',?_,?_⟩
  · intro pos
    exact ⟨obs_norm _ _,obs_nonneg hq hq' _,support_le _ _,
      fun p => by unfold target; split <;> linarith,
      center_is_mean hq hq' hh'.le pos,block_covariance hq hq' hh'.le pos⟩
  · intro est
    obtain ⟨pos,hpos⟩ := least_favorable hq hq' hb' he h est
    have ew : (s:ℝ)*((1/q)-1)/4 = (s:ℝ)*(h^2/4) := by
      field_simp
      linarith [congrArg ((s:ℝ) * ·) hh']
    exact ⟨pos,ew.trans_le hpos⟩

#print axioms finite_variance_lower
end AllMean
