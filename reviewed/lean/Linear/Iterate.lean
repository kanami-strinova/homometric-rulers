import OneDefs
noncomputable section
namespace LinearCode.Gauss
namespace Lift
variable {I : Type} {i j : I} {f g : Fn I}
variable {A : (ℝ → ℝ) → ℝ}

lemma constUni (r : ℝ) : Uni (fun _ => r) := by
  simpa using Uni.scale r (.mon 0)

lemma mulUni {p q : ℝ → ℝ} (u : Uni p) (v : Uni q) : Uni (fun t => p t * q t) := by
  induction u with
  | mon k =>
    induction v with
    | mon l => simpa only [pow_add] using Uni.mon (k+l)
    | add _ _ a b => simpa only [mul_add] using a.add b
    | scale r _ h => simpa only [mul_left_comm r] using Uni.scale r h
  | add _ _ a b => simpa only [add_mul] using a.add b
  | scale r _ h => simpa only [mul_assoc] using Uni.scale r h

lemma constA (a : OneMoments A) (v : ℝ) : A (fun _ => v) = v := by
  have u := a.scale v (.mon 0)
  rw [a.mon] at u
  simpa [scalar] using u

inductive Sep (i : I) : Fn I → Prop
  | term {c} (k : ℕ) : Free i c → Sep i (fun x => c x * x i ^ k)
  | sum {u v} : Sep i u → Sep i v → Sep i (fun x => u x + v x)

lemma mulFree (u : Free i f) (v : Free i g) : Free i (fun x => f x*g x) :=
  ⟨u.1.mul v.1,fun x y h => by dsimp; rw [u.2 x y h,v.2 x y h]⟩

lemma sepMul (u : Sep i f) (v : Sep i g) : Sep i (fun x => f x*g x) := by
  induction u with
  | @term c k hc =>
    induction v with
    | @term d l hd =>
      convert Sep.term (k+l) (mulFree hc hd) using 1
      funext x
      rw [pow_add]
      ring
    | sum _ _ a b => simpa only [mul_add] using a.sum b
  | sum _ _ a b => simpa only [add_mul] using a.sum b

lemma separate (i : I) (p : Poly f) : Sep i f := by
  induction p with
  | const c => simpa using Sep.term (i:=i) 0 (c:=fun _ => c) ⟨.const c,fun _ _ _ => rfl⟩
  | coord j =>
    by_cases e : j = i
    · subst j
      simpa using Sep.term (i:=i) 1 (c:=fun _ => 1) ⟨.const _,fun _ _ _ => rfl⟩
    simpa using Sep.term (i:=i) 0 (c:=fun x => x j) ⟨.coord j,fun _ _ h => h j e⟩
  | add _ _ a b => exact a.sum b
  | mul _ _ a b => exact sepMul a b

variable [DecidableEq I]
def step (A : (ℝ → ℝ) → ℝ) (i : I) (f : Fn I) : Fn I :=
  fun x => A (fun t => f (Function.update x i t))

lemma sectionUni (i : I) (p : Poly f) (x : I → ℝ) :
    Uni (fun t => f (Function.update x i t)) := by
  induction p with
  | const c => exact constUni c
  | coord j =>
    by_cases e : j = i
    · subst j
      simpa using Uni.mon 1
    simpa only [Function.update_of_ne e] using constUni (x j)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact mulUni a b

lemma step_add (a : OneMoments A) (i : I) (pf : Poly f) (pg : Poly g) :
    step A i (fun x => f x + g x) = fun x => step A i f x + step A i g x := by
  funext x
  exact a.add (sectionUni i pf x) (sectionUni i pg x)

lemma step_scale (a : OneMoments A) (i : I) (r : ℝ) (p : Poly f) :
    step A i (fun x => r*f x) = fun x => r * step A i f x := by
  funext x
  exact a.scale r (sectionUni i p x)

lemma free_update (p : Free i f) (x : I → ℝ) (t : ℝ) : f (Function.update x i t) = f x :=
  p.2 _ _ fun _ ne => Function.update_of_ne ne _ _

lemma step_monomial (a : OneMoments A) (p : Free i f) (k : ℕ) :
    step A i (fun x => f x * x i ^ k) = fun x => f x * scalar k := by
  funext x
  unfold step
  simp only [free_update p,Function.update_self]
  rw [a.scale _ (.mon k),a.mon]

lemma step_poly (a : OneMoments A) (i : I) (p : Poly f) : Poly (step A i f) := by
  suffices ∀ {u}, Sep i u → Poly u ∧ Poly (step A i u) from (this (separate i p)).2
  intro u h
  induction h with
  | term k q =>
    rw [step_monomial a q]
    exact ⟨q.1.mul ((Poly.coord _).pow k),q.1.mul (.const _)⟩
  | sum _ _ u v =>
    rw [step_add a _ u.1 v.1]
    exact ⟨u.1.add v.1,u.2.add v.2⟩

lemma step_free (a : OneMoments A) (p : Free i f) (j : I) : Free i (step A j f) := by
  refine ⟨step_poly a _ p.1,?_⟩
  intro x y h
  unfold step
  congr 1
  funext t
  apply p.2
  intro k ne
  by_cases e : k = j
  · subst k; simp
  · rw [Function.update_of_ne e,Function.update_of_ne e,h k ne]

lemma step_other (a : OneMoments A) (p : Poly f) (ne : i ≠ j) (k : ℕ) :
    step A j (fun x => f x * x i ^ k) = fun x => step A j f x * x i ^ k := by
  funext x
  unfold step
  simp only [Function.update_of_ne ne]
  simpa only [mul_comm ((x i)^k)] using a.scale (x i ^ k) (sectionUni j p x)
end Lift
end LinearCode.Gauss