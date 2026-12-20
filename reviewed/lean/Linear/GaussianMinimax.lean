import GaussianTriple
import GaussianExpectation
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}

variable {I A : Type} [Fintype I] [Fintype A]

/-- Upper bounds feasible for the mean model against *all finite uniforms*
with the required mean and covariance bound. Restriction to this adversary
is sufficient for a lower bound, as one may choose as many atoms as needed. -/
def meanCaps (n : ℕ) (v : A → Space I) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ est : Space (Fin n × I) → Space I,
    ∀ x, Hull v x → ∀ (U : Type) [Fintype U] [Nonempty U] (Z : U → Space I),
      (∀ i, (∑ a, Z a i) / num U = x i) →
      (∀ y, (∑ a, (dot (fun i => Z a i - x i) y)^2)/num U ≤ norm y) →
      (∑ z : Fin n → U, err x (est (fun p => Z (z p.1) p.2))) / (num U)^n ≤ b}

/-- Feasible caps for the specified product-moment functional. -/
def normalCaps (n : ℕ) (v : A → Space I) (c : Bool) (E : Fn (Fin n × I) → ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ est : Space (Fin n × I) → Space I,
    ∀ x, Hull v x → ∃ σ : Space I, (∀ i, 0 < σ i ∧ (σ i)^2 = 1+x i) ∧
      E (fun g => err (est (raw c x σ g)) x) ≤ b}

lemma mean_bound {t s : ℝ} (h : Hard k r n t) (g : Comparison k r n t s) :
    (2:ℝ)^r/64 ≤ sInf (meanCaps n (vertices (k:=k) (r:=r) t)) := by
  obtain ⟨hne,hm,hv,hd⟩ := h
  apply le_csInf
  · refine ⟨4*2^r,by positivity,fun _ _ => 0,?_⟩
    intro x hx U _ _ Z _ _
    have p := (g.2 x hx).2.1
    have d : err x (fun _ => 0) = norm x := by simp [err,norm]
    simp only [d,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    rw [div_le_iff₀ (pow_pos (numpos U) n),mul_comm]
    exact mul_le_mul_of_nonneg_right p (by positivity)
  · rintro b ⟨_,est,cap⟩
    obtain ⟨a,ha⟩ := hd est
    exact ha.trans (cap _ (vertex _ a) (Noise k r) (draw t a) (hm a) (hv a))

lemma normal_bound {t s : ℝ} (g : Comparison k r n t s) (hs : 0 < s)
    {E : Fn (Fin n × Coord k r) → ℝ} (he : ProductMoments E) (c : Bool) :
    sInf (normalCaps n (vertices (k:=k) (r:=r) t) c E) ≤ rate r s := by
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  refine ⟨by unfold rate;positivity, rule n c (vertices t) (2^r),?_⟩
  intro x hx
  obtain ⟨_,_,σ,hσ,d⟩ := g.2 x hx
  exact ⟨σ,hσ,(d c).eval he (Piece.loss _ _ _ _ _ _) (fun _ => sum_nonneg fun _ _ => sq_nonneg _)⟩

#print axioms mean_bound
#print axioms normal_bound
end LinearCode.Gauss
