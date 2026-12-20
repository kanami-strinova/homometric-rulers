import GaussianCaps
import Domain
import NormalSeparation
open MeasureTheory Finset
noncomputable section
namespace LinearCode.Gauss.Normal
open LinearCode.Law
variable {I A : Type} [Fintype I] [Fintype A]
variable {k r n : ℕ} {t s b : ℝ}

lemma shrink {J : Type} [Fintype J] {g f : Space J → ℝ}
    (h : cap (law J) g b) (hf : Measurable f) (p : ∀ x, 0 ≤ f x)
    {d : ℝ} (hd : 0 < d) (le : ∀ x, f x ≤ g x / d) :
    cap (law J) f (b/d) := by
  have hi := h.1.div_const d
  have ha := hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (p x)]; exact le x)
  refine ⟨ha,(integral_mono ha hi le).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right h.2 hd.le

lemma shifted_err {v : A → Space I} {est : Est n I}
    (h : ∀ x, Hull v x → ∃ σ : Space I, (∀ i, 0 < σ i ∧ (σ i)^2 = 1+x i) ∧
      cap (law (Fin n × I)) (fun g => err (est (raw false x σ g)) x) b)
    (x : Space I) (p : Hull v x) :
    cap (law (Fin n × I)) (fun g => err (est (g + fun i => x i.2)) x) b := by
  obtain ⟨σ,_,c⟩ := h x p
  have e : (fun g : Space (Fin n × I) => raw false x σ g) =
      (fun g => g + fun i => x i.2) := by
    funext g i
    exact add_comm _ _
  exact (show (fun g => err (est (raw false x σ g)) x) = _ from
    congrArg (fun u => fun g => err (est (u g)) x) e) ▸ c

theorem benchmark_pos (h : Hard k r n t) (g : Comparison k r n t s) (hs : 0 < s) :
    0 < benchmark k r n t := by
  obtain ⟨x,hx,i,hi⟩ := nontrivial h
  let D : Space (Fin n × Coord k r) := fun p => x p.2
  obtain ⟨c,hc,test⟩ := Shift.two_point D
  have hd : 0 < (x i)^2 := sq_pos_of_ne_zero hi
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  refine lt_of_lt_of_le (show 0 < c*(x i)^2/2 by positivity) ?_
  apply le_csInf (show (experiment n (vertices (k:=k) (r:=r) t) false).Nonempty from
    ⟨_,actual_estimator g hs false⟩)
  rintro b ⟨_,est,m,all⟩
  have z := shifted_err all 0 g.1
  have a : cap (law (Fin n × Coord k r)) (fun u => err (est u) 0) b := by
    change cap _ (fun u => err (est (u+0)) 0) b at z
    simpa using z
  have w := shifted_err all x hx
  let f := fun u => est u i / x i
  have mf : Measurable f := ((measurable_pi_apply i).comp m).div_const _
  have z0 : cap (law (Fin n × Coord k r)) (fun u => (f u)^2) (b/(x i)^2) := by
    apply shrink a (mf.pow_const 2) (fun _ => sq_nonneg _) hd
    intro u
    rw [show f u = est u i / x i from rfl, div_pow]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [err,Pi.zero_apply,sub_zero] using
      (single_le_sum (f:=fun j => (est u j - (0 : Space (Coord k r)) j)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
  have z1 : cap (law (Fin n × Coord k r)) (fun u => (f (u+D)-1)^2) (b/(x i)^2) := by
    apply shrink w (((mf.comp (measurable_id.add measurable_const)).sub measurable_const).pow_const 2) (fun _ => sq_nonneg _) hd
    intro u
    simp only [Function.comp_apply,id_eq]
    rw [show f (u+D)-1 = (est (u+D) i - x i) / x i by unfold f; field_simp, div_pow]
    exact div_le_div_of_nonneg_right (single_le_sum (f:=fun j => (est (u+D) j - x j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) hd.le
  have p := (test f mf z0.1 z1.1).trans (add_le_add z0.2 z1.2)
  rw [← add_div, le_div_iff₀ hd] at p
  linarith only [p]

#print axioms benchmark_pos
end LinearCode.Gauss.Normal