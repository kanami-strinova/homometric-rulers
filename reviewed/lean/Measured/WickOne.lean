import Nonvacuous
open Finset
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I : Type} {E : Fn I → ℝ} {i : I} {f g : Fn I}

def W (s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => x*W s (n+1) x - s^2*(n+1)*W s n x

lemma raising (s : ℝ) (n : ℕ) (x : ℝ) :
    W s (n+1) x = x*W s n x - s^2*n*W s (n-1) x := by
  cases n <;> simp only [Nat.cast_succ,Nat.cast_zero,Nat.add_sub_cancel]
  · simp [W]
  · rfl

lemma poly_W (s : ℝ) (n : ℕ) (p : Poly f) : Poly (fun x => W s n (f x)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact .const 1
    | succ n =>
      simp only [raising s n,sub_eq_add_neg]
      exact (p.mul (ih n (by omega))).add (by
        simpa using (Poly.const (-1)).mul ((Poly.const (s^2*n)).mul (ih (n-1) (by omega))))

lemma diff_W (s y : ℝ) (i : I) (n : ℕ) :
    Part i (fun x => W s n (y+s*x i))
      (fun x => s*n*W s (n-1) (y+s*x i)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [W] using pconst i 1
    | succ n =>
      have u : Part i (fun x => y+s*x i) (fun _ => s) := by
        simpa using (pconst i y).add ((pconst i s).mul (pcoord i))
      have v := u.mul (ih n (by omega))
      have z := (pconst i (-(s^2*n))).mul (ih (n-1) (by omega))
      convert v.add z using 1
      · funext x; rw [raising]; ring
      · funext x
        cases n with
        | zero => simp [W]
        | succ k =>
          simp only [Nat.add_sub_cancel,Nat.cast_succ]
          rw [raising s k]
          ring

lemma sub_poly (a : Poly f) (b : Poly g) : Poly (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using a.add ((Poly.const (-1)).mul b)

lemma ibp_W (s y : ℝ) (n : ℕ) (p : Part i f g) :
    Null (fun x => W s (n+1) (y+s*x i) * f x -
      W s n (y+s*x i) * (y*f x+s*g x)) := by
  convert (((diff_W s y i n).mul p).ibp).scale s using 1
  funext x
  rw [raising]
  ring

lemma eq_expect (e : ProductMoments E) (p : Poly f) (q : Poly g)
    (z : Null (fun x => f x - g x)) : E f = E g := by
  have u := z.eval e
  have h : (fun x => f x - g x) = fun x => f x + (-1)*g x := by funext;ring
  rw [h,e.add p ((Poly.const _).mul q),e.scale _ q] at u
  linarith [u.2]

lemma const_part (p : Free i f) : Part i f (fun _ => 0) := by
  simpa using Part.mono 0 p

lemma wicker (e : ProductMoments E) (s y : ℝ) (n : ℕ) (p : Free i f) :
    E (fun x => W s n (y+s*x i)*f x) = y^n * E f := by
  have w (k : ℕ) := poly_W s k ((Poly.const y).add ((Poly.const s).mul (Poly.coord i)))
  induction n with
  | zero => simp [W]
  | succ n ih =>
    have u := eq_expect e ((w (n+1)).mul p.1)
      ((w n).mul ((Poly.const y).mul p.1)) (by simpa using ibp_W s y n (const_part p))
    rw [u]
    simp only [mul_left_comm _ y]
    rw [e.scale _ ((w n).mul p.1),ih,pow_succ]
    ring

lemma centered (e : ProductMoments E) (n : ℕ) (p : Free i f) :
    E (fun x => W 1 n (x i)*f x) = if n=0 then E f else 0 := by
  have h := wicker e 1 0 n p
  cases n <;> simpa using h

lemma gram_step (e : ProductMoments E) (n m : ℕ) (p : Free i f) :
    E (fun x => W 1 (n+1) (x i)*(W 1 m (x i)*f x)) =
      m * E (fun x => W 1 n (x i)*(W 1 (m-1) (x i)*f x)) := by
  have w (k : ℕ) := poly_W 1 k (Poly.coord i)
  have d : Part i (fun x => W 1 m (x i)*f x)
      (fun x => (m:ℝ)*W 1 (m-1) (x i)*f x) := by
    simpa using (diff_W 1 0 i m).mul (const_part p)
  rw [← e.scale m ((w n).mul ((w (m-1)).mul p.1))]
  apply eq_expect e ((w (n+1)).mul ((w m).mul p.1))
    ((Poly.const _).mul ((w n).mul ((w (m-1)).mul p.1)))
  convert ibp_W 1 0 n d using 1
  funext x;ring

theorem gram (e : ProductMoments E) (n m : ℕ) (p : Free i f) :
    E (fun x => W 1 n (x i)*(W 1 m (x i)*f x)) =
      if n=m then (n.factorial : ℝ)*E f else 0 := by
  induction n generalizing m with
  | zero =>
    simp only [show ∀ z, W 1 0 z = 1 from fun _ => rfl,one_mul]
    rw [centered e m p]
    simp [eq_comm]
  | succ n ih =>
    rw [gram_step e n m p,ih]
    cases m <;> simp [Nat.factorial_succ,mul_ite,mul_assoc]
    split <;> simp_all

#print axioms wicker
#print axioms gram
end PriorCheck.Wick