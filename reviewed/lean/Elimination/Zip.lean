import Fold
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S T A B : Finset V} {a b x : V} {E H : Rel V}
variable {ds : List ℕ} {k : ℕ}

def KConn (E : Rel V) (S : Finset V) (k : ℕ) :=
  ∀ D : Finset V, D.card < k → Conn E (S \ D)

lemma KConn.up (h : KConn E S k) (u : Sub E H S) : KConn H S k :=
  fun D c => (h D c).up (u.small sdiff_subset)

lemma KConn.drop (h : KConn E S k) (sy : Sym E) (c : Clique E (nb E S x)) :
    KConn E (S.erase x) k := by
  intro D hd
  have e : (S.erase x) \ D = (S \ D).erase x := by ext; simp [and_assoc]
  rw [e]; exact (h D hd).drop sy sdiff_subset c

lemma KConn.degree (h : KConn E S k) (hx : x ∈ S) :
    min (S.erase x).card k ≤ (nb E S x).card := by
  by_cases t : k ≤ (nb E S x).card
  · exact le_trans (min_le_right ..) t
  let D := nb E S x
  have c := h D (Nat.lt_of_not_ge t)
  have s : S.erase x ⊆ D := by
    intro y hy
    obtain ⟨n,m⟩ := mem_erase.mp hy
    by_contra r
    have e := c (fun z => z = x) (by
      intro i _ j hj g f
      change i = x at f
      subst i
      by_contra nj
      exact (mem_sdiff.mp hj).2 (mem_nb.mpr ⟨nj,(mem_sdiff.mp hj).1,g⟩))
      x (by simp [D,hx]) y (mem_sdiff.mpr ⟨m,r⟩) rfl
    exact n e
  exact le_trans (min_le_left ..) (card_le_card s)

/-- Split cost into a fixed low-degree part and a monotone excess. -/
def excess (f : ℕ → ℕ) (k d : ℕ) := f d - f k
def base (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f (min n k) + base f k n

lemma base_k (f : ℕ → ℕ) {n : ℕ} (h : n ≤ k) :
    base f k n = cost f (ramp n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u : n ≤ k := by omega
    rw [base, min_eq_left u, ih u,ramp_succ,cost_cons]

lemma base_large (f : ℕ → ℕ) {n : ℕ} (h : k ≤ n) :
    base f k n = cost f (ramp k) + (n-k)*f k := by
  induction n with
  | zero => have z : k = 0 := by omega
            subst k; simp [base]
  | succ n ih =>
    by_cases a : k ≤ n
    · rw [base,min_eq_right a, ih a,show n+1-k=n-k+1 by omega, Nat.succ_mul]; omega
    have b : k = n+1 := by omega
    subst k
    rw [base_k f (le_refl _),Nat.sub_self,Nat.zero_mul]; rfl

lemma Run.cap {S : Finset V} {ds : List ℕ} (r : Run E S ∅ ds) (k : ℕ)
    {f : ℕ → ℕ} (hf : Inc f) :
    cost f ds ≤ base f k S.card + cost (excess f k) ds := by
  cases r with
  | stop => simp [base]
  | @step _ _ z us hz _ ht =>
    have l := ht.cap k hf
    have e := hf (card_le_card (nb_sub E S z))
    rw [card_succ hz,base,cost_cons,cost_cons]
    unfold excess at *
    by_cases a : (S.erase z).card ≤ k
    · rw [min_eq_left a]; omega
    · rw [min_eq_right (by omega)]; omega
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hz

lemma Run.floorCost {S : Finset V} {ds : List ℕ} (r : Run E S ∅ ds)
    (sy : Sym E) (h : KConn E S k) {f : ℕ → ℕ} (hf : Inc f) :
    base f k S.card + cost (excess f k) ds ≤ cost f ds := by
  cases r with
  | stop => simp [base]
  | @step _ _ z us hz cl ht =>
    have l := ht.floorCost sy (h.drop sy cl) hf
    have a := hf (h.degree hz)
    have b := hf (min_le_right (S.erase z).card k)
    rw [card_succ hz,base,cost_cons,cost_cons]
    unfold excess at *
    omega
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hz

lemma pairTail (sy : Sym E) (e : E a b) : Clique E {a,b} := by
  intro i hi j hj n
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with h|h <;> rcases hj with g|g <;> subst i <;> subst j
  · exact (n rfl).elim
  · exact e
  · exact sy e
  · exact (n rfl).elim

lemma liveSide (eq : S = A ∪ B) (sep : ∀ i ∈ A, i ∉ B) (b : V) :
    live S B b = insert b A := by
  have e : S \ B = A := by
    subst S; ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun t => t.1.resolve_right t.2,fun h => ⟨Or.inl h,sep i h⟩⟩
  rw [live,e]

lemma liveTail (ha : a ∉ B) (_hb : b ∈ B) :
    live {a,b} B b = {a,b} := by
  ext i
  by_cases e : i = a
  · subst i; simp [ha]
  by_cases f : i = b
  · subst i; simp
  simp [e,f]

lemma zipBase {p q : ℕ} (kp : k ≤ p) (kq : k ≤ q) (lo : 2 ≤ k) (f : ℕ → ℕ) :
    base f k (p+1) + base f k (q+1) + (k-2)*f k =
    base f k (p+q) + cost f (ramp k) := by
  rw [base_large f (show k ≤ p+1 by omega),base_large f (show k ≤ q+1 by omega),
      base_large f (show k ≤ p+q by omega)]
  have t := congrArg (fun z => z*f k)
    (show (p+1-k)+(q+1-k)+(k-2)=p+q-k by omega)
  simp only [Nat.add_mul] at t
  omega

def Cut (E : Rel V) (S A B : Finset V) (a b : V) (k : ℕ) : Prop :=
  S = A ∪ B ∧ (∀ i ∈ A, i ∉ B) ∧ a ∈ A ∧ b ∈ B ∧ E a b ∧
  Conn E A ∧ Conn E B ∧ KConn E S k ∧ k ≤ A.card ∧ k ≤ B.card ∧ 2 ≤ k

/-- A lower bound under arbitrary connected bipartitions. The two
    contracted chordal graphs come with explicit perfect traces.
    All costs are expressed without truncated subtraction. -/
theorem zipChordal (sy : Sym E) (cut : Cut E S A B a b k) (r : Run E S ∅ ds) :
    ∃ u v, Run (fused E B b) (insert b A) ∅ u ∧ Run (fused E A a) (insert a B) ∅ v ∧
      ∀ f, Inc f → cost f u + cost f v + (k-2)*f k ≤ cost f ds + cost f (ramp k) := by
  obtain ⟨eq,sep,ha,hb,e,ca,cb,kc,pa,pb,lo⟩ := cut
  have sa : A ⊆ S := by rw [eq]; exact subset_union_left
  have sb : B ⊆ S := by rw [eq]; exact subset_union_right
  have rev : ∀ i ∈ B, i ∉ A := fun i iB iA => sep i iA iB
  have an := sep _ ha
  have bn := rev _ hb
  have ab : a ≠ b := fun t => an (t.symm ▸ hb)
  have card : S.card = A.card + B.card := by
    rw [eq,card_union_of_disjoint (disjoint_left.mpr (fun i h => sep i h))]
  have cl := pairTail sy e
  have sub : ({a,b} : Finset V) ⊆ S := insert_subset_iff.mpr ⟨sa ha,singleton_subset_iff.mpr (sb hb)⟩
  obtain ⟨ts,rt,ct⟩ := root r sy cl sub
  obtain ⟨u,v,ru,rv,l⟩ := rt.both sy (activeStart sb hb cb) (by simp)
    (activeStart sa ha ca) (by simp) (by intro z zS; rw [eq] at zS; exact mem_union.mp zS)
  rw [liveSide eq sep,liveTail an hb] at ru
  have eq' : S = B ∪ A := eq.trans (union_comm A B)
  have tail : live {a,b} A a = {a,b} := by
    have pair : ({a,b} : Finset V) = {b,a} := by ext i; simp [or_comm]
    rw [pair]; exact liveTail bn ha
  rw [liveSide eq' rev,tail] at rv
  have cl1 : Clique (fused E B b) {a,b} := fun _ h _ j n => .inl (cl h j n)
  have cl2 : Clique (fused E A a) {a,b} := fun _ h _ j n => .inl (cl h j n)
  have p := ru.join (finishClique cl1)
  have q := rv.join (finishClique cl2)
  refine ⟨_,_,p,q,fun f hf => ?_⟩
  have x := p.cap k hf
  have y := q.cap k hf
  have z := r.floorCost sy kc hf
  have lem : Inc (excess f k) := fun _ _ le => Nat.sub_le_sub_right (hf le) _
  have ll := l _ lem
  have d := ct (excess f k)
  have small : cost (excess f k) (ramp ({a,b} : Finset V).card) = 0 := by
    have a0 := hf (show 0 ≤ k by omega)
    have a1 := hf (show 1 ≤ k by omega)
    rw [card_pair ab]
    simp [ramp,excess, Nat.sub_eq_zero_of_le a0, Nat.sub_eq_zero_of_le a1]
  rw [card_insert_of_not_mem bn,cost_app (excess f k),small] at x
  rw [card_insert_of_not_mem an,cost_app (excess f k),small] at y
  rw [card] at z
  rw [small] at d
  have t := zipBase pa pb lo f
  omega
#print axioms zipChordal
end Chol

