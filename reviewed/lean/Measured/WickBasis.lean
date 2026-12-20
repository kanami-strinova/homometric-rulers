import WickProduct
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I : Type} [Fintype I] {f g : Fn I} {s : ℝ}

inductive Span (s : ℝ) : Fn I → Prop
  | basis (a : Idx I) : Span s (Wp s a)
  | add {f g} : Span s f → Span s g → Span s (fun x => f x + g x)
  | scale (r : ℝ) {f} : Span s f → Span s (fun x => r*f x)

lemma split_Wp (a : Idx I) (i : I) (s : ℝ) (x : I → ℝ) :
    Wp s a x = W s (a i) (x i) * ∏ j ∈ univ.erase i, W s (a j) (x j) :=
  (mul_prod_erase _ _ (mem_univ i)).symm

lemma update (a : Idx I) (i : I) (s : ℝ) (x : I → ℝ) (k : ℕ) :
    Wp s (Function.update a i k) x = W s k (x i) * ∏ j ∈ univ.erase i, W s (a j) (x j) := by
  rw [split_Wp _ i,Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma coord_span (i : I) (p : Span s f) : Span s (fun x => x i * f x) := by
  induction p with
  | basis a =>
    convert (Span.basis (s:=s) (Function.update a i (a i+1))).add
      ((Span.basis (Function.update a i (a i-1))).scale (s^2*a i)) using 1
    funext x
    rw [update,update,split_Wp _ i,raising]
    ring
  | add _ _ u v => simpa only [mul_add] using u.add v
  | scale r _ h => simpa only [mul_left_comm r] using h.scale r

lemma mul_span (p : Poly f) (q : Span s g) : Span s (fun x => f x * g x) := by
  induction p generalizing g with
  | const c => exact q.scale c
  | coord i => exact coord_span i q
  | add _ _ a b => simpa only [add_mul] using (a q).add (b q)
  | mul _ _ a b => simpa only [mul_assoc] using a (b q)

lemma span (s : ℝ) (p : Poly f) : Span s f := by
  have u : Span (I:=I) s (fun _ => 1) := by
    convert Span.basis (s:=s) (I:=I) 0 using 1
    funext x
    simp [Wp,W]
  simpa using mul_span p u

def comb (S : Finset (Idx I)) (c : Idx I → ℝ) (s : ℝ) (x : I → ℝ) :=
  ∑ a ∈ S, c a * Wp s a x

lemma enlarge {S T : Finset (Idx I)} (le : S ⊆ T) (c : Idx I → ℝ) :
    comb S c s = comb T (fun a => if a ∈ S then c a else 0) s := by
  funext x
  unfold comb
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr le]

lemma represent (p : Span s f) : ∃ S c, (0 : Idx I) ∈ S ∧ f = comb S c s := by
  induction p with
  | basis a =>
    refine ⟨{0,a},fun b => if b=a then 1 else 0,by simp,?_⟩
    funext x
    simp [comb,ite_mul]
  | scale r _ ih =>
    obtain ⟨S,c,z,rfl⟩ := ih
    exact ⟨S,fun a => r*c a,z,by funext x;simp [comb,mul_sum,mul_assoc]⟩
  | add _ _ ih jh =>
    obtain ⟨S,c,z,rfl⟩ := ih
    obtain ⟨T,d,_,rfl⟩ := jh
    refine ⟨S ∪ T,fun a => (if a ∈ S then c a else 0) + (if a ∈ T then d a else 0),
      mem_union_left T z,?_⟩
    rw [enlarge (subset_union_left (s₁:=S) (s₂:=T)) c,
      enlarge (subset_union_right (s₁:=S) (s₂:=T)) d]
    funext x
    simp only [comb,add_mul,sum_add_distrib]

lemma W0 (n : ℕ) (x : ℝ) : W 0 n x = x^n := by
  induction n with
  | zero => simp [W]
  | succ n ih => rw [raising,ih,pow_succ];ring

lemma Wp0 (a : Idx I) (x : I → ℝ) : Wp 0 a x = mon a x := by simp [Wp,W0,mon]

lemma poly_comb (S : Finset (Idx I)) (c : Idx I → ℝ) (s : ℝ) : Poly (comb S c s) :=
  poly_sum S _ (fun a => (Poly.const (c a)).mul (poly_Wp s a))

omit [Fintype I] in
lemma poly_obs (p : Poly f) (y : I → ℝ) (s : ℝ) : Poly (fun x => f (obs y s x)) := by
  induction p with
  | const r => exact .const _
  | coord i => exact (Poly.const _).add ((Poly.const _).mul (.coord i))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma inverse_comb {E : Fn I → ℝ} (e : ProductMoments E) (S : Finset (Idx I))
    (c : Idx I → ℝ) (s : ℝ) (y : I → ℝ) :
    E (fun x => comb S c s (obs y s x)) = comb S c 0 y := by
  unfold comb
  rw [sum_E e S (fun a x => c a * Wp s a (obs y s x))
    (fun a => (Poly.const _).mul (poly_obs (poly_Wp s a) y s))]
  exact sum_congr rfl fun a _ => by rw [e.scale _ (poly_obs (poly_Wp s a) y s),inverse_monomial e,Wp0]

#print axioms represent
#print axioms inverse_comb
end PriorCheck.Wick