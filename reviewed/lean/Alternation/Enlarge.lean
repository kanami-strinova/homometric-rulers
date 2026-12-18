import TransferRisk
open Finset
noncomputable section
namespace Ranking.Thickening
variable {Ω I : Type} [Fintype I]
variable {d t r w₀ σ H : ℝ} {K C : Set (Arr I)} {P : Arr I → Law Ω}

def plus (a : Arr I) (t : ℝ) (c : Arr I) : Arr I := fun j => a j + t*c j
def enlarge (K C : Set (Arr I)) (t : ℝ) : Set (Arr I) :=
  {b | ∃ a ∈ K, ∃ c ∈ C, b = plus a t c}

omit [Fintype I] in
lemma incl (zero : 0 ∈ C) : K ⊆ enlarge K C t :=
  fun a h => ⟨a,h,0,zero,by funext j; simp [plus]⟩

lemma shift_norm (a c : Arr I) (t : ℝ) :
    loss a (plus a t c) = t^2 * energy c := by
  simp only [loss,plus,energy,mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma shift_in_ball {a c : Arr I} (hd : 0 < d) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (ha : energy a ≤ d/16) (hc : energy c ≤ d) :
    energy (plus a t c) ≤ d := by
  have aux : energy (plus a t c) ≤ 2*energy a + 2*t^2*energy c := by
    simp only [plus,energy,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith only [sq_nonneg (a j - t*c j)]
  have h : t^2 ≤ 1/16 := by nlinarith
  linarith only [aux,ha,mul_le_mul_of_nonneg_left hc (sq_nonneg t),
    mul_le_mul_of_nonneg_right h hd.le,hd]

/-- Variational upper bound allowing an arbitrary positive slack.
    It does not require a minimizer to exist. -/
def upper (P : Arr I → Law Ω) (K : Set (Arr I)) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : Ω → Arr I, ∀ a ∈ K,
    (P a).ok (errors f a) ∧ (P a).avg (errors f a) ≤ B + ε

def least (P : Arr I → Law Ω) (K : Set (Arr I)) (B : ℝ) : Prop :=
  upper P K B ∧ ∀ b, upper P K b → B ≤ b

/-- Both marginal models in Section 7 have this form. These hypotheses
    explicitly retain (i) Pinsker, (ii) one of the covariance or shift KL
    bounds, (iii) integrability of the clipped loss on the observed sample.
    The number of recorded coordinates is allowed to depend on the design. -/
structure Observed (P : Arr I → Law Ω) (K C : Set (Arr I)) (d t σ H : ℝ) : Prop where
  clips : ∀ f : Ω → Arr I, (∀ a ∈ K, (P a).ok (errors f a)) →
    ∀ b ∈ enlarge K C t, ∀ u, (P b).ok (errors (clipped d f) u)
  marginal : ∀ a ∈ K, ∀ c ∈ C, ∃ δ kl n p : ℝ,
    TV (P a) (P (plus a t c)) δ ∧ n*p ≤ H^2 ∧ 2*δ^2 ≤ kl ∧
      (kl ≤ n*p*t^2 ∨ kl ≤ n*p*t^2/(2*σ^2))

theorem grow {B : ℝ} (hd : 0 < d) (hr : 0 < r) (hr' : r ≤ 1)
    (hs : 0 < σ) (hh : 0 ≤ H) (hw : 0 < w₀) (hc : 0 ∈ C)
    (aK : ∀ a ∈ K, energy a ≤ d/16) (aC : ∀ c ∈ C, energy c ≤ d)
    (obs : Observed P K C d (radius r w₀ σ H) σ H)
    (up : upper P K B) :
    upper P (enlarge K C (radius r w₀ σ H)) (B + d*w₀) := by
  let τ := radius r w₀ σ H
  obtain ⟨hτ,rτ,cost⟩ := charge hr hw hs hh
  intro ε he
  obtain ⟨f,hf⟩ := up ε he
  have ok := obs.clips f (fun a h => (hf a h).1)
  refine ⟨clipped d f,?_⟩
  rintro b ⟨a,ha,c,hc',rfl⟩
  have hb : plus a τ c ∈ enlarge K C τ := ⟨a,ha,c,hc',rfl⟩
  obtain ⟨δ,kl,n,p,hvt,hsize,hp,hkl⟩ := obs.marginal a ha c hc'
  have δle : δ ≤ tvCost σ H τ := by
    rcases hkl with h|h
    · exact covariance_tv hτ.le hs hh hsize hp h
    · exact shift_tv hτ.le hs hh hsize hp h
  have h1 : energy a ≤ d := by linarith only [aK a ha,hd]
  have h2 := shift_in_ball hd hτ.le (by linarith only [rτ,hr']) (aK a ha) (aC c hc')
  have dst : loss a (plus a τ c) ≤ d*τ^2 := by
    rw [shift_norm,mul_comm d]
    exact mul_le_mul_of_nonneg_left (aC c hc') (sq_nonneg τ)
  have bgt : 4*τ + 4*δ ≤ w₀ := by linarith only [cost,δle]
  have risk := transfer f hd h1 h2 hτ dst hvt bgt (hf a ha).1
    (ok a (incl hc ha) a) (ok _ hb a) (ok _ hb _)
  exact ⟨ok _ hb _,risk.trans (by linarith only [(hf a ha).2])⟩

theorem minimax_change {B R : ℝ} (hd : 0 < d) (hr : 0 < r) (hr' : r ≤ 1)
    (hs : 0 < σ) (hh : 0 ≤ H) (hw : 0 < w₀) (hc : 0 ∈ C)
    (aK : ∀ a ∈ K, energy a ≤ d/16) (aC : ∀ c ∈ C, energy c ≤ d)
    (obs : Observed P K C d (radius r w₀ σ H) σ H)
    (lo : least P K B) (hi : least P (enlarge K C (radius r w₀ σ H)) R) :
    B ≤ R ∧ R ≤ B + d*w₀ := by
  refine ⟨lo.2 R ?_, hi.2 _ (grow hd hr hr' hs hh hw hc aK aC obs lo.1)⟩
  intro ε he
  obtain ⟨f,hf⟩ := hi.1 ε he
  exact ⟨f,fun a ha => hf a (incl hc ha)⟩

#print axioms shift_norm
#print axioms shift_in_ball
#print axioms grow
#print axioms minimax_change
end Ranking.Thickening
