import GaussianPieces
open Finset
noncomputable section
namespace LinearCode.Gauss
variable {I : Type} [Fintype I]

variable {f g : Fn I} {i : I} {E : Fn I → ℝ}

/-- Scalar raw moments, determined without an exponential integral. -/
def scalar : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => ((k:ℝ)+1)*scalar k

/-- The moment interface uses only polynomial linearity, scalar moments
factored from independent coordinates, and monotonicity for nonnegative
piecewise polynomial losses dominated by a polynomial. It need not be linear or monotone on all real-valued functions.
No existence of a measure or a functional is assumed by the certificate
theorems in GaussianModels and GaussianTriple. -/
structure ProductMoments (E : Fn I → ℝ) : Prop where
  const (a : ℝ) : E (fun _ => a) = a
  add {f g : Fn I} : Poly f → Poly g → E (fun x => f x + g x) = E f + E g
  scale (a : ℝ) {f : Fn I} : Poly f → E (fun x => a*f x) = a*E f
  ind {c : Fn I} {i : I} (k : ℕ) : Free i c →
    E (fun x => c x * x i ^ k) = E c * scalar k
  mono {f g : Fn I} : Piece f → (∀ x, 0 ≤ f x) → Poly g → (∀ x, f x ≤ g x) → E f ≤ E g

omit [Fintype I] in
lemma Poly.pow (pf : Poly f) (k : ℕ) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (Poly.const (I:=I) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul pf

omit [Fintype I] in
lemma Null.eval (e : ProductMoments E) (hf : Null f) : Poly f ∧ E f = 0 := by
  induction hf with
  | zero => exact ⟨.const 0,e.const _⟩
  | add _ _ a b => exact ⟨a.1.add b.1,by rw [e.add a.1 b.1,a.2,b.2,add_zero]⟩
  | scale a _ h => exact ⟨(Poly.const a).mul h.1,by rw [e.scale a h.1,h.2,mul_zero]⟩
  | @step i c k hc =>
    let p := fun n : ℕ => hc.1.mul ((Poly.coord i).pow n)
    have u (x : I → ℝ) : c x * (x i^(k+1) - (k:ℝ)*x i^(k-1)) =
        c x * x i^(k+1) + (-(k:ℝ)) * (c x * x i^(k-1)) := by ring
    simp only [u]
    have h : scalar (k+1) = (k:ℝ)*scalar (k-1) := by
      cases k <;> simp [scalar]
    have a := p (k+1)
    have b := p (k-1)
    refine ⟨a.add ((Poly.const _).mul b),?_⟩
    rw [e.add a ((Poly.const _).mul b), e.scale _ b, e.ind (k+1) hc, e.ind (k-1) hc,h]
    ring

omit [Fintype I] in
lemma Upper.eval {b : ℝ} (h : Upper f b) (e : ProductMoments E)
    (hp : Piece f) (hf : ∀ x, 0 ≤ f x) : E f ≤ b := by
  obtain ⟨z,hz,d⟩ := h
  obtain ⟨p,q⟩ := hz.eval e
  refine (e.mono hp hf ((Poly.const b).add p) d).trans ?_
  rw [e.add (.const b) p,e.const,q,add_zero]

#print axioms Null.eval
#print axioms Upper.eval
end LinearCode.Gauss
