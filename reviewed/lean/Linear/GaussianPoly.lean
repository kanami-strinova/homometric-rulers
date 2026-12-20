import RankRisk
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type}
abbrev Fn (I : Type) := (I → ℝ) → ℝ

/-- All polynomial syntax is interpreted as actual functions. -/
inductive Poly : Fn I → Prop
  | const (c : ℝ) : Poly (fun _ => c)
  | coord (i : I) : Poly (fun x => x i)
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)

def Free (i : I) (c : Fn I) : Prop :=
  Poly c ∧ ∀ x y, (∀ j, j ≠ i → x j = y j) → c x = c y

/-- Each generator has mean zero under independent coordinates with
the one-variable Gaussian moment recurrence m_{k+1} = k m_{k-1}.
This is an explicit algebraic certificate, with no measure axioms. -/
inductive Null : Fn I → Prop
  | zero : Null (fun _ => 0)
  | step {i : I} {c : Fn I} (k : ℕ) : Free i c →
      Null (fun x => c x * (x i ^ (k+1) - k * x i ^ (k-1)))
  | add {f g} : Null f → Null g → Null (fun x => f x + g x)
  | scale {f} (a : ℝ) : Null f → Null (fun x => a * f x)

def Moment (f : Fn I) (m : ℝ) := Null (fun x => f x - m)
def Upper (f : Fn I) (b : ℝ) := ∃ z : Fn I, Null z ∧ ∀ x, f x ≤ b + z x

variable {f g h k : Fn I} {i : I} {a b : ℝ}

lemma mconst (c : ℝ) : Moment (I:=I) (fun _ => c) c := by
  simpa only [Moment,sub_self] using (Null.zero (I:=I))

lemma Moment.add (hf : Moment f a) (hg : Moment g b) :
    Moment (fun x => f x + g x) (a+b) := by
  unfold Moment
  convert Null.add hf hg using 1
  funext x; ring

lemma Moment.smul (hf : Moment f a) (r : ℝ) :
    Moment (fun x => r*f x) (r*a) := by
  unfold Moment
  simpa only [mul_sub] using Null.scale r hf

lemma Moment.replace (hf : Moment f a) (e : Null (fun x => g x - f x)) :
    Moment g a := by
  unfold Moment
  convert Null.add e hf using 1
  funext x; ring

lemma msum {J : Type} (S : Finset J) (p : J → Fn I) (v : J → ℝ)
    (h : ∀ j ∈ S, Moment (p j) (v j)) :
    Moment (fun x => ∑ j ∈ S, p j x) (∑ j ∈ S, v j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (mconst (I:=I) 0)
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih (fun a ha => h a (mem_insert_of_mem ha)))

inductive Part (i : I) : Fn I → Fn I → Prop
  | mono {c : Fn I} (k : ℕ) : Free i c →
      Part i (fun x => c x*x i^k) (fun x => c x*(k*x i^(k-1)))
  | add {f g h k} : Part i f h → Part i g k → Part i
      (fun x => f x+g x) (fun x => h x+k x)

lemma pconst (i : I) (b : ℝ) : Part i (fun _ => b) (fun _ => 0) := by
  simpa using (Part.mono (i:=i) (c:=fun _ => b) 0 ⟨.const b,by simp⟩)

lemma pcoord (i : I) : Part i (fun x => x i) (fun _ => 1) := by
  simpa using (Part.mono (i:=i) (c:=fun _ => 1) 1 ⟨.const 1,by simp⟩)

lemma pother {i j : I} (h : j ≠ i) : Part i (fun x => x j) (fun _ => 0) := by
  simpa using (Part.mono (i:=i) (c:=fun x => x j) 0 ⟨.coord j,fun _ _ e => e _ h⟩)

lemma Part.ibp (d : Part i f g) : Null (fun x => x i*f x - g x) := by
  induction d with
  | mono m h =>
    convert Null.step m h using 1
    funext x; rw [pow_succ]; ring
  | add a b ha hb =>
    convert Null.add ha hb using 1
    funext x;ring

lemma Part.mul (a : Part i f h) (b : Part i g k) :
    Part i (fun x => f x*g x) (fun x => h x*g x+f x*k x) := by
  induction a with
  | add a b ha hb =>
    convert Part.add ha hb using 1 <;> funext x <;> ring
  | @mono c m hc =>
    induction b with
    | add a b ha hb =>
      convert Part.add ha hb using 1 <;> funext x <;> ring
    | @mono e n he =>
      have hz : Free i (fun x => c x*e x) :=
        ⟨hc.1.mul he.1,fun x y q => by dsimp; rw [hc.2 x y q,he.2 x y q]⟩
      convert Part.mono (m+n) hz using 1
      · funext x; rw [pow_add]; ring
      · funext x
        cases m <;> cases n <;> simp [pow_succ,pow_add] <;> ring

lemma Part.pow (a : Part i f g) (m : ℕ) :
    Part i (fun x => f x^m) (fun x => m*f x^(m-1)*g x) := by
  induction m with
  | zero => simpa using pconst i 1
  | succ n ih =>
    convert ih.mul a using 1
    funext x
    cases n <;> simp [pow_succ]
    ring

#print axioms Part.ibp
#print axioms Part.pow
end LinearCode.Gauss
