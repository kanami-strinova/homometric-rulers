import InverseFrame
open Finset Classical Filter MeasureTheory Matrix
open scoped Topology ComplexOrder InnerProductSpace
noncomputable section
namespace PriorCheck.Inverse
open LinearCode.Gauss Scatter
open Wish (Mx law)
variable {I C J : Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype J]
    {A R : Mx I} {M : ℕ} {u : Fin M → Mx I → ℝ} {b : Fin M → ℝ}
set_option maxHeartbeats 1400000

def Components (C : Type) [Fintype C] (u : Fin M → Mx I → ℝ) (b : Fin M → ℝ) :=
  ∃ f : Fin M → Space I C, (∀ k, ∃ p, Poly p ∧ Represents (f k) p) ∧
    (∀ k, u k 0 = 0) ∧
    (∀ k, ∀ᶠ Y in 𝓝 (0 : Mx I), Y.IsHermitian → ⟪f k,lvec C (1+Y)⟫_ℝ = u k Y) ∧
    (∀ k, ‖f k‖^2 ≤ b k) ∧ ∀ k l, k ≠ l → ⟪f k,f l⟫_ℝ = 0

lemma Components.combine (data : Components C u b) :
    ∃ (x : Space I C) (p : Fn (Axis I)), Poly p ∧ Represents x p ∧
      (∀ᶠ Y in 𝓝 (0 : Mx I), Y.IsHermitian → ⟪x,lvec C (1+Y)⟫_ℝ = ∑ k, u k Y) ∧
      (∑ k, u k 0) = 0 ∧ ⟪x,x⟫_ℝ ≤ ∑ k, b k := by
  obtain ⟨f,h,zero,mix,le,ortho⟩ := data
  choose p hp ep using h
  have rep : Represents (∑ k, f k) (fun x => ∑ k, p k x) := by
    simpa only [one_smul,one_mul] using rep_sum f p ep (fun _ => 1) univ
  refine ⟨_,_,Stat.psum _ p hp,rep,?_,sum_eq_zero (fun k _ => zero k),?_⟩
  · filter_upwards [eventually_all.mpr mix] with Y hY hy
    rw [sum_inner]
    exact sum_congr rfl fun k _ => hY k hy
  · rw [sum_inner]
    apply sum_le_sum
    intro k _
    rw [inner_sum,sum_eq_single_of_mem k (mem_univ _)]
    · rw [real_inner_self_eq_norm_sq]
      exact le k
    · intro j _ hj
      exact ortho k j (Ne.symm hj)

lemma Components.local_noise (data : Components C u b) (hr : IsUnit R) (eq : R * Rᴴ = A) :
    ∃ p, Poly p ∧
      (∀ᶠ B in 𝓝 A, B.PosDef → mean C B p = ∑ k, u k (white R B - 1)) ∧
      mean C A p = 0 ∧ mean C A (fun x => (p x)^2) ≤ ∑ k, b k := by
  obtain ⟨x,p,h,r,m,z,v⟩ := data.combine
  have a : ∀ᶠ B in 𝓝 A, B.PosDef → mean C B (pull R p) = ∑ k, u k (white R B - 1) := by
    filter_upwards [(white_tends hr eq).eventually m,(white_tends hr eq).eventually
      (square_mem C)] with B hm ht hb
    have herm := (white_pos hr hb).1.sub isHermitian_one
    have mem := ht herm
    have t := hm herm
    rw [add_sub_cancel] at mem t
    exact (response C hr eq hb _).trans ((map_response hr eq h r mem).trans t)
  refine ⟨pull R p,pull_poly R h,a,?_,?_⟩
  · have hA : A.PosDef := eq ▸ Wish.cov_pos hr
    rw [a.self_of_nhds hA, at_base hr eq, sub_self, z]
  · simp only [sq]
    exact (map_inner hr eq h h r r).le.trans v

lemma Components.local_rule (data : Components C u b) (hr : IsUnit R)
    (eq : R * Rᴴ = A) (t : ℝ) :
    ∃ p, Poly p ∧
      (∀ᶠ B in 𝓝 A, B.PosDef → mean C B p = t + ∑ k, u k (white R B - 1)) ∧
      ∀ v : ℝ, mean C A (fun x => (p x - v)^2) ≤ (t-v)^2 + ∑ k, b k := by
  obtain ⟨p,h,m,z,v⟩ := data.local_noise hr eq
  refine ⟨fun x => t + p x,(Poly.const _).add h,?_,?_⟩
  · filter_upwards [m] with B q hb
    letI := Wish.law_prob C hb
    rw [← q hb,mean,integral_add (integrable_const _) (wish_poly_int C hb h)]
    simp [mean]
  · intro r
    have ha : A.PosDef := eq ▸ Wish.cov_pos hr
    letI := Wish.law_prob C ha
    have a := wish_poly_int C ha h
    have c := wish_poly_int C ha (h.pow 2)
    have i : Integrable (fun Z => (t-r)^2 + 2*(t-r)*p (scatter Z)) (law C A) :=
      (integrable_const _).add (a.const_mul _)
    unfold mean at z v ⊢
    simp_rw [show ∀ y : ℝ, t+y-r = t-r+y from fun y => by ring,add_sq]
    rw [integral_add i c,integral_add (integrable_const _) (a.const_mul _),
      integral_const_mul,z]
    simpa using add_le_add (le_refl ((t-r)^2)) v

#print axioms Components.combine
#print axioms Components.local_rule
end PriorCheck.Inverse