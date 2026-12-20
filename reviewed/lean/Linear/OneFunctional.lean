import OneDefs
import ScalarApprox
open Finset
noncomputable section
namespace LinearCode.Gauss
open Approx
namespace UniLimit
variable {f g : ℝ → ℝ} {a b : ℝ}

def Has (f : ℝ → ℝ) (a : ℝ) : Prop := Tends (fun n => A n f) a

lemma plus (hf : Has f a) (hg : Has g b) : Has (fun t => f t + g t) (a+b) := by
  simpa only [Has,A,sum_add_distrib,mul_add] using Tends.add hf hg

lemma times (c : ℝ) (hf : Has f a) : Has (fun t => c*f t) (c*a) := by
  unfold Has
  convert Tends.mul (Tends.const c) hf using 1
  funext n
  simp only [A, ← mul_sum]
  ring

lemma preserve (hf : Has f a) (hg : Has g b) (h : ∀ t, f t ≤ g t) : a ≤ b := by
  have u := plus hg (times (-1) hf)
  have l : 0 ≤ b + (-1)*a := by
    apply Tends.nonneg u
    intro n
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by
      dsimp only
      linarith [h (value n i)])
  linarith

lemma nonneg (hf : Has f a) (h : ∀ t, 0 ≤ f t) : 0 ≤ a :=
  Tends.nonneg hf (fun n => mul_nonneg (by positivity) (sum_nonneg fun i _ => h (value n i)))

lemma has_limit (mom : ∀ k : ℕ, Has (fun t => t^k) (scalar k)) (hf : Uni f) :
    ∃ a, Has f a := by
  induction hf with
  | mon k => exact ⟨_,mom k⟩
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨_,plus ha hb⟩
  | scale c _ h =>
    obtain ⟨a,ha⟩ := h
    exact ⟨_,times c ha⟩

/-- All bounds obtained from majorizing polynomials. The extension on
nonpolynomial functions requires no claim of linearity there. -/
def bounds (f : ℝ → ℝ) : Set ℝ :=
  {b | ∃ g, Uni g ∧ Has g b ∧ ∀ t, f t ≤ g t}

open Classical in
def outer (f : ℝ → ℝ) : ℝ := if (bounds f).Nonempty then sInf (bounds f) else 0

lemma member (hf : Uni f) (ha : Has f a) : a ∈ bounds f :=
  ⟨f,hf,ha,fun _ => le_rfl⟩

lemma coincides (hf : Uni f) (ha : Has f a) : outer f = a := by
  have m := member hf ha
  have u : (bounds f).Nonempty := ⟨_,m⟩
  have lower : ∀ b ∈ bounds f, a ≤ b := by
    rintro b ⟨g,_,hb,h⟩
    exact preserve ha hb h
  rw [outer,if_pos u]
  exact le_antisymm (csInf_le ⟨a,lower⟩ m) (le_csInf u lower)

lemma zero_le (hf : ∀ t, 0 ≤ f t) : ∀ b ∈ bounds f, 0 ≤ b := by
  rintro b ⟨g,_,hb,h⟩
  exact nonneg hb fun t => (hf t).trans (h t)

lemma positive (hf : ∀ t, 0 ≤ f t) : 0 ≤ outer f := by
  unfold outer
  split
  · exact le_csInf (by assumption) (zero_le hf)
  · exact le_rfl

lemma upper (hf : ∀ t, 0 ≤ f t) (hg : Uni g) (hb : Has g b)
    (h : ∀ t, f t ≤ g t) : outer f ≤ b := by
  have m : b ∈ bounds f := ⟨g,hg,hb,h⟩
  rw [outer,if_pos (show (bounds f).Nonempty from ⟨b,m⟩)]
  exact csInf_le ⟨0,zero_le hf⟩ m

end UniLimit
open UniLimit

theorem one_of_moments (mom : ∀ k : ℕ, Tends (fun n => A n (fun t => t^k)) (scalar k)) :
    ∃ F, OneMoments F := by
  refine ⟨outer,fun k => coincides (.mon k) (mom k),?_,?_,?_,fun hf => positive hf⟩
  · intro f g hf hg
    obtain ⟨a,ha⟩ := has_limit mom hf
    obtain ⟨b,hb⟩ := has_limit mom hg
    rw [coincides hf ha,coincides hg hb,coincides (hf.add hg) (plus ha hb)]
  · intro r f hf
    obtain ⟨a,ha⟩ := has_limit mom hf
    rw [coincides hf ha,coincides (hf.scale r) (times r ha)]
  · intro f g hf hg h
    obtain ⟨b,hb⟩ := has_limit mom hg
    rw [coincides hg hb]
    exact upper hf hg hb h

theorem one_exists : ∃ F, OneMoments F := one_of_moments Approx.moments

#print axioms one_of_moments
#print axioms one_exists
end LinearCode.Gauss
