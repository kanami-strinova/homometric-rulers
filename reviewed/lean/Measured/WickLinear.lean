import WickExactRisk
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I J : Type} [Fintype I] [Fintype J]
set_option maxHeartbeats 900000

def applyU (U : J → I → ℝ) (x : I → ℝ) : J → ℝ := fun a => ∑ b, U a b * x b

variable {Q : Fn J}

omit [Fintype J] in
theorem poly_applyU (U : J → I → ℝ) (p : Poly Q) :
    Poly (fun x => Q (applyU U x)) := by
  induction p with
  | const c => exact .const c
  | coord a =>
    exact poly_sum univ (fun i x => U a i*x i)
      (fun i => (Poly.const _).mul (.coord i))
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

omit [Fintype J] in
lemma applyU_add (U : J → I → ℝ) (x y : I → ℝ) :
    applyU U (x+y) = applyU U x + applyU U y := by
  funext i
  simp [applyU,mul_add,sum_add_distrib]

omit [Fintype J] in
lemma poly_shift (p : Poly Q) (y : J → ℝ) : Poly (fun h => Q (y+h)) := by
  induction p with
  | const c => exact .const c
  | coord a => exact (Poly.const (y a)).add (.coord a)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

def PathRule (Q : Fn J) (d : J → Fn J) : Prop :=
  ∀ (u : ℝ → J → ℝ) (v : J → ℝ) (t : ℝ),
    (∀ j, HasDerivAt (fun a => u a j) (v j) t) →
      HasDerivAt (fun a => Q (u a)) (∑ j, d j (u t)*v j) t

lemma gradient (p : Poly Q) : ∃ d : J → Fn J, (∀ j, Poly (d j)) ∧ PathRule Q d := by
  induction p with
  | const c =>
    refine ⟨fun _ _ => 0,fun _ => .const _,?_⟩
    intro u v t _
    simpa using hasDerivAt_const t c
  | coord i =>
    refine ⟨fun j _ => if j=i then 1 else 0,fun _ => .const _,?_⟩
    intro u v t h
    simpa [ite_mul] using h i
  | @add f g _ _ a b =>
    obtain ⟨d,p,h⟩ := a
    obtain ⟨e,q,k⟩ := b
    refine ⟨fun j x => d j x + e j x,fun j => (p j).add (q j),?_⟩
    intro u v t r
    simpa only [add_mul,sum_add_distrib] using (h u v t r).add (k u v t r)
  | @mul f g pf pg a b =>
    obtain ⟨d,p,h⟩ := a
    obtain ⟨e,q,k⟩ := b
    refine ⟨fun j x => d j x * g x + f x * e j x,
      fun j => ((p j).mul pg).add (pf.mul (q j)),?_⟩
    intro u v t r
    convert (h u v t r).mul (k u v t r) using 1
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
lemma update_deriv (x : I → ℝ) (i j : I) :
    HasDerivAt (fun t => Function.update x i t j) (if j=i then 1 else 0) (x i) := by
  by_cases h : j=i
  · subst j;simpa using hasDerivAt_id' (x i)
  · simpa only [Function.update_of_ne h,if_neg h] using hasDerivAt_const (x i) (x j)

lemma path_axis (p : Poly Q) : (∀ j, Poly (axisD j Q)) ∧ PathRule Q (fun j => axisD j Q) := by
  obtain ⟨d,hd,r⟩ := gradient p
  have e (j : J) : axisD j Q = d j := by
    funext y
    have b := r (Function.update y j) (fun k => if k=j then 1 else 0) (y j) (update_deriv y j)
    simpa [axisD,mul_ite] using b.deriv
  simp_rw [e]
  exact ⟨hd,r⟩

lemma along_poly (p : Poly Q) (l : List J) : Poly (along l Q) := by
  induction l with
  | nil => exact p
  | cons j l ih => exact (path_axis ih).1 j

omit [Fintype J] in
lemma applyU_deriv (U : J → I → ℝ) (x : I → ℝ) (i : I) (j : J) :
    HasDerivAt (fun t => applyU U (Function.update x i t) j) (U j i) (x i) := by
  have d := HasDerivAt.sum (u:=univ) (A:=fun b t => U j b * Function.update x i t b)
    (A':=fun b => U j b * (if b=i then 1 else 0))
    (fun b _ => (update_deriv x i b).const_mul (U j b))
  simpa [applyU,mul_ite] using d

lemma chain_applyU (U : J → I → ℝ) (p : Poly Q) (x : I → ℝ) (i : I) :
    HasDerivAt (fun t => Q (applyU U (Function.update x i t)))
      (∑ j, axisD j Q (applyU U x)*U j i) (x i) := by
  have d := (path_axis p).2 (fun t => applyU U (Function.update x i t))
    (fun j => U j i) (x i) (applyU_deriv U x i)
  simpa only [Function.update_eq_self] using d

lemma split_word_sum {n : ℕ} (g : Word J (n+1) → ℝ) :
    (∑ a, g a) = ∑ b : J, ∑ a : Word J n, g (Fin.cons b a) := by
  let e := Fin.consEquiv (n:=n) (fun _ => J)
  rw [← Equiv.sum_comp e g,Fintype.sum_prod_type]
  rfl

lemma along_applyU (U : J → I → ℝ) (p : Poly Q) {n : ℕ} (w : Word I n) (x : I → ℝ) :
    along (List.ofFn w) (fun h => Q (applyU U h)) x =
      ∑ a : Word J n, along (List.ofFn a) Q (applyU U x) * ∏ k, U (a k) (w k) := by
  induction n generalizing x with
  | zero => simp [along]
  | succ n ih =>
    let v : Word I n := fun k => w k.succ
    let c (a : Word J n) := ∏ k, U (a k) (v k)
    have r := HasDerivAt.sum (u:=univ)
      (A:=fun (a : Word J n) t =>
        along (List.ofFn a) Q (applyU U (Function.update x (w 0) t)) * c a)
      (A':=fun a =>
        (∑ b, axisD b (along (List.ofFn a) Q) (applyU U x) * U b (w 0)) * c a)
      (fun a _ => (chain_applyU U (along_poly p (List.ofFn a)) x (w 0)).mul_const (c a))
    have e : along (List.ofFn v) (fun h => Q (applyU U h)) =
        fun z => ∑ a : Word J n, along (List.ofFn a) Q (applyU U z) * c a :=
      funext (ih v)
    rw [List.ofFn_succ,along]
    change axisD (w 0) (along (List.ofFn v) (fun h => Q (applyU U h))) x = _
    rw [e,axisD,r.deriv,split_word_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    simp [List.ofFn_succ,along,Fin.prod_univ_succ,c,v,mul_assoc]

theorem jet_applyU (U : J → I → ℝ) (p : Poly Q) (x : I → ℝ) {j : ℕ} (w : Word I j) :
    along (List.ofFn w) (fun h => Q (applyU U (x+h))) 0 / j.factorial =
      ∑ a : Word J j, (along (List.ofFn a) (fun h => Q (applyU U x+h)) 0 / j.factorial) *
        ∏ k, U (a k) (w k) := by
  have z : applyU U 0 = 0 := by funext; simp [applyU]
  simp only [applyU_add]
  rw [along_applyU U (poly_shift p (applyU U x)),z,sum_div]
  exact sum_congr rfl fun _ _ => by ring

#print axioms poly_applyU
#print axioms chain_applyU
#print axioms along_applyU
#print axioms jet_applyU
end PriorCheck.Wick