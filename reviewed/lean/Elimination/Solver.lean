import Bellman
import Mathlib.Data.Finset.Max
open Finset
noncomputable section
namespace Chol.Bellman
open Pareto
variable {V : Type} [DecidableEq V] {G : Rel V} {S T : Finset V} {f : ℕ → ℕ}

/-- Each transition can read the row at x after eliminating x. This is
    the bit-mask identity used by the independent residual-graph program. -/
lemma row_read (s : Sym G) {x : V} (h : x ∉ T) :
    nb (residual G (insert x T)) (S \ insert x T) x =
    nb (residual G T) (S \ T) x := by
  rw [residual_insert s h, sdiff_insert]
  ext i
  simp [elim,and_left_comm,and_comm,and_assoc]

def solve (G : Rel V) (S : Finset V) (f : ℕ → ℕ) : ℕ → Finset V → ℕ
  | 0, _ => 0
  | k+1, T => if ht : T.Nonempty then
      let a := fun x => solve G S f k (T.erase x) + f (nb (residual G T) (S \ T) x).card
      (T.image a).min' (ht.image a)
    else 0

def dp (G : Rel V) (S : Finset V) (f : ℕ → ℕ) (T : Finset V) := solve G S f T.card T

lemma nil_dp (G : Rel V) (S : Finset V) (f : ℕ → ℕ) : dp G S f ∅ = 0 := by
  simp [dp,solve]

lemma transition (s : Sym G) (S : Finset V) (f : ℕ → ℕ) :
    Bounds G S f (dp G S f) := by
  refine ⟨nil_dp ..,?_⟩
  intro T _ x hx
  have n := (mem_sdiff.mp hx).2
  have hn := insert_nonempty x T
  rw [← row_read s n,dp,card_insert_of_not_mem n,solve,dif_pos hn]
  apply min'_le
  exact mem_image.mpr ⟨x,mem_insert_self ..,by simp [erase_insert n,dp]⟩

lemma last (s : Sym G) (S : Finset V) (f : ℕ → ℕ) (ht : T.Nonempty) :
    ∃ x ∈ T, dp G S f T = dp G S f (T.erase x) +
      f (nb (residual G (T.erase x)) (S \ T.erase x) x).card := by
  have h0 := ht
  obtain ⟨y,hy⟩ := h0
  have he := card_succ hy
  let a := fun x => solve G S f (T.erase y).card (T.erase x) +
    f (nb (residual G T) (S \ T) x).card
  have et : dp G S f T = (T.image a).min' (ht.image a) := by
    rw [dp,he,solve,dif_pos ht]
  obtain ⟨x,hx,h⟩ := mem_image.mp (min'_mem (T.image a) (ht.image a))
  have k : (T.erase x).card = (T.erase y).card := by
    rw [card_erase_of_mem hx,card_erase_of_mem hy]
  refine ⟨x,hx,?_⟩
  rw [et,← h,← row_read s (show x ∉ T.erase x by simp),insert_erase hx,dp,k]

lemma prepend {T : Finset V} (s : Sym G) (f : ℕ → ℕ) (sub : T ⊆ S)
    {z : List ℕ} (p : Play (residual G T) (S \ T) z) :
    ∃ u, Play G S u ∧ cost f u = dp G S f T + cost f z := by
  by_cases e : T = ∅
  · subst T
    exact ⟨z,by simpa [residual] using p,by simp [nil_dp]⟩
  obtain ⟨x,hx,h⟩ := last s S f (nonempty_iff_ne_empty.mpr e)
  have step : Play (residual G (T.erase x)) (S \ T.erase x)
      ((nb (residual G (T.erase x)) (S \ T.erase x) x).card :: z) := by
    apply Play.step (mem_sdiff.mpr ⟨sub hx,by simp⟩)
    rw [← residual_insert s (by simp),← sdiff_insert,insert_erase hx]
    exact p
  obtain ⟨u,hu,eu⟩ := prepend (T := T.erase x) s f (Subset.trans (erase_subset x T) sub) step
  exact ⟨u,hu,by rw [h,eu,cost_cons,Nat.add_assoc]⟩
termination_by T.card
decreasing_by exact card_erase_lt_of_mem hx

/-- Exact abstract correctness for every symmetric graph and additive
    degree cost, without assuming that the cost is monotone. -/
theorem optimum (s : Sym G) (S : Finset V) (f : ℕ → ℕ) :
    (∀ z, Play G S z → dp G S f S ≤ cost f z) ∧
    ∃ u, Play G S u ∧ cost f u = dp G S f S := by
  obtain ⟨u,p,e⟩ := prepend s f (Subset.rfl : S ⊆ S) (z := [])
    (by rw [sdiff_self]; exact .nil _)
  exact ⟨lower s (transition s S f),u,p,by simpa using e⟩

open Cert

def value25 (f : ℕ → ℕ) := dp (edge graph) (range 25) f (range 25)

/-- Exact equivalence. The right side consists of the three concrete
    finite DP evaluations. This theorem does not evaluate them. -/
theorem block_iff :
    Base (edge graph) (range 25) ↔
    value25 edges = 104 ∧ value25 flops = 742 ∧ value25 score = 2527 := by
  constructor
  · rintro ⟨lb,⟨a,ha,ea,fa⟩,⟨b,hb,eb,fb⟩⟩
    obtain ⟨e,x,hx,ex⟩ := optimum symmetry (range 25) edges
    obtain ⟨f,y,hy,fy⟩ := optimum symmetry (range 25) flops
    obtain ⟨c,z,hz,cz⟩ := optimum symmetry (range 25) score
    have i := e a ha
    have j := f b hb
    have k := c a ha
    have l := lb x hx
    have m := lb y hy
    have n := lb z hz
    rw [score_eq] at k cz
    unfold value25
    omega
  · rintro ⟨et,ft,lt⟩
    exact base_of_labels (transition symmetry _ _) (transition symmetry _ _)
      (transition symmetry _ _) et ft lt

#print axioms block_iff
#print axioms row_read
#print axioms optimum
end Chol.Bellman
