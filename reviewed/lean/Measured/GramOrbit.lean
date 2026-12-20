import GramHermitian
import Mathlib.Algebra.MvPolynomial.Funext
open scoped Topology InnerProductSpace ComplexConjugate
open Matrix Finset
noncomputable section
namespace PriorCheck.Slot
open Wish
variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

def labels (x : Index S D) (i : S) : D × D := (x.1 i,x.2 i)

def counts (x : Index S D) : D × D →₀ ℕ :=
  ∑ i, Finsupp.single (labels x i) 1

omit [DecidableEq S] [Fintype D] in
lemma counts_apply (x : Index S D) (c : D × D) :
    counts x c = Fintype.card {i // labels x i = c} := by
  simp only [counts,Finsupp.finset_sum_apply,Finsupp.single_apply,
    Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

omit [Fintype D] [DecidableEq S] in
lemma counts_perm {x y : Index S D} (h : counts x = counts y) :
    ∃ p : Equiv.Perm S, bothPerm p x = y := by
  let e : ∀ c : D × D, {i // labels y i = c} ≃ {i // labels x i = c} :=
    fun c => Fintype.equivOfCardEq (by rw [← counts_apply,← counts_apply,h])
  let p := Equiv.ofFiberEquiv e
  have he (i : S) : labels x (p i) = labels y i :=
    (e (labels y i) ⟨i,rfl⟩).property
  exact ⟨p,Prod.ext (funext fun i => congrArg Prod.fst (he i))
    (funext fun i => congrArg Prod.snd (he i))⟩

omit [Fintype D] [DecidableEq D] in
lemma eval_at_counts (u : D × D → ℂ) (x : Index S D) (a : ℂ) :
    MvPolynomial.eval u (MvPolynomial.monomial (counts x) a) = (∏ i, u (labels x i)) * a := by
  unfold counts
  generalize (univ : Finset S) = s
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm, MvPolynomial.monomial_add_single,pow_one,
      map_mul,MvPolynomial.eval_X,ih,prod_insert hi]
    ring

lemma symmetric_zero {f : Tensor S D} (hf : ∀ p, move p f = f) (hm : f ∈ (hermSpan S D)ᗮ) :
    f = 0 := by
  let p : MvPolynomial (D × D) ℂ :=
    ∑ x : Index S D, MvPolynomial.monomial (counts x) (star (f x))
  have hp : p = 0 := by
    apply MvPolynomial.funext
    intro u
    let W : Mx D := Matrix.of (fun i j => u (i,j))
    have he := (Submodule.mem_orthogonal' _ _).mp hm _ (hermSpan_power S W)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    simp only [p,map_sum,eval_at_counts,map_zero]
    exact he
  ext x : 1
  have h := congrArg (MvPolynomial.coeff (counts x)) hp
  simp only [p,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_zero,← Finset.sum_filter] at h
  let T := univ.filter (fun y : Index S D => counts y = counts x)
  have hs : ∑ y ∈ T, star (f y) = ∑ _y ∈ T, star (f x) := by
    refine sum_congr rfl (fun y hy => ?_)
    obtain ⟨q,hq⟩ := counts_perm (mem_filter.mp hy).2
    rw [← hq]
    exact congrArg (fun g : Tensor S D => star (g y)) (hf q).symm
  rw [hs,Finset.sum_const,nsmul_eq_mul] at h
  have hc : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (card_pos.mpr (show T.Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).ne'
  simpa using (mul_eq_zero.mp h).resolve_left hc

#print axioms symmetric_zero
end PriorCheck.Slot