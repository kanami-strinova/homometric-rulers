import GaussianModels
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {A J : Type} [Fintype A] [Nonempty A] {n : ℕ}

/-- Explicit finite arithmetic and comparison expressions. This
syntactic property suffices for Borel measurability. In particular the
choice operator in greedy only breaks ties between finitely many options. -/
inductive Piece : Fn J → Prop where
  | const (c : ℝ) : Piece (fun _ => c)
  | coord (j : J) : Piece (fun x => x j)
  | add {f g} : Piece f → Piece g → Piece (fun x => f x + g x)
  | mul {f g} : Piece f → Piece g → Piece (fun x => f x * g x)
  | select {B : Type} [Fintype B] (a : Finset B → ℝ) (d : B → Fn J) :
      (∀ b, Piece (d b)) → Piece (fun x =>
        a (univ.filter fun i => ∀ j, d i x ≤ d j x))

lemma Piece.sub {f g : Fn J} (p : Piece f) (q : Piece g) :
    Piece (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using p.add ((Piece.const (-1)).mul q)

lemma Piece.sq {f : Fn J} (p : Piece f) : Piece (fun x => f x ^ 2) := by
  simpa only [pow_two] using p.mul p

lemma Piece.sum {B : Type} (s : Finset B) (f : B → Fn J) (h : ∀ a, Piece (f a)) :
    Piece (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Piece.const (J:=J) 0)
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using (h i).add ih

lemma Piece.pick (v : A → Space I) (z : Space J → Space I)
    (h : ∀ i, Piece (fun x => z x i)) (i : I) :
    Piece (fun x => Gauss.pick v (z x) i) := by
  let a : Finset A → ℝ := fun s => if hs : s.Nonempty then v hs.choose i else 0
  have e (x : Space J) : Gauss.pick v (z x) i = a (opt v (z x)) := by
    simp only [a,dif_pos (hasopt v (z x)),Gauss.pick]
  simp only [e]
  refine Piece.select a (fun j x => dot (z x) (v j)) ?_
  exact fun j => Piece.sum univ (fun k x => z x k * v j k)
    (fun k => (h k).mul (.const _))

lemma Piece.greedy (v : A → Space I) (y : Space J → Space I)
    (h : ∀ i, Piece (fun x => y x i)) (m : ℕ) (i : I) :
    Piece (fun x => Gauss.greedy v (y x) m i) := by
  induction m generalizing i with
  | zero => exact .const _
  | succ m ih =>
    exact ((Piece.const (1-step m)).mul (ih i)).add
      ((Piece.const (step m)).mul (Piece.pick v
        (fun x k => Gauss.greedy v (y x) m k - y x k) (fun k => (ih k).sub (h k)) i))

lemma Piece.loss (v : A → Space I) (x σ : Space I) (c : Bool) (q : ℝ) (n : ℕ) :
    Piece (fun g => err (rule n c v q (raw c x σ g)) x) := by
  have p (i : I) : Piece (fun g : Space (Fin n × I) => stat c (raw c x σ g) i) := by
    simp only [stat,div_eq_mul_inv]
    refine Piece.mul (Piece.sum univ (fun t g => noise c (raw c x σ g (t,i))) ?_) (.const _)
    intro t
    cases c
    · exact (Piece.const (x i)).add (.coord (t,i))
    · exact (((Piece.const (σ i)).mul (.coord (t,i))).sq).sub (.const 1)
  exact Piece.sum univ (fun i g => (rule n c v q (raw c x σ g) i - x i)^2)
    (fun i => ((Piece.greedy v (fun g => stat c (raw c x σ g)) p
      ((exists_nat_gt (16*(4*q))).choose + 1) i).sub (.const _)).sq)

#print axioms Piece.loss
end LinearCode.Gauss
