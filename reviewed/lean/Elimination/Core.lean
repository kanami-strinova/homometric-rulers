import Mathlib.Data.Finset.Card
/- A finite graph uses a symmetric adjacency relation, restricted to a finite
   set of live vertices. Loops are ignored. Traces list open degrees. -/
open Finset
open scoped Classical
noncomputable section
namespace Chol
abbrev Rel (V : Type) := V → V → Prop
variable {V : Type} [DecidableEq V] {S T K : Finset V} {x y : V} {E : Rel V}

def Sym (E : Rel V) : Prop := ∀ ⦃x y⦄, E x y → E y x
def Clique (E : Rel V) (K : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → E x y
def nb (E : Rel V) (S : Finset V) (x : V) := (S.erase x).filter (E x)
@[simp] lemma mem_nb : y ∈ nb E S x ↔ y ≠ x ∧ y ∈ S ∧ E x y := by
  simp [nb, and_assoc]
lemma nb_sub (E : Rel V) (S : Finset V) (x : V) : nb E S x ⊆ S.erase x :=
  filter_subset .. 
omit [DecidableEq V] in
lemma Clique.sub (h : Clique E K) (s : S ⊆ K) : Clique E S :=
  fun _ i _ j => h (s i) (s j)

def cost (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => f d + cost f ds
@[simp] lemma cost_nil (f : ℕ → ℕ) : cost f [] = 0 := rfl
@[simp] lemma cost_cons (f : ℕ → ℕ) (d : ℕ) (ds : List ℕ) :
    cost f (d::ds) = f d + cost f ds := rfl
@[simp] lemma cost_app (f : ℕ → ℕ) (a b : List ℕ) :
    cost f (a++b) = cost f a + cost f b := by
  induction a with
  | nil => simp
  | cons d a ih => simp [ih, Nat.add_assoc]

def ramp : ℕ → List ℕ
  | 0 => []
  | n+1 => n :: ramp n
@[simp] lemma ramp_zero : ramp 0 = [] := rfl
@[simp] lemma ramp_succ (n : ℕ) : ramp (n+1) = n :: ramp n := rfl
def Inc (f : ℕ → ℕ) := ∀ ⦃a b⦄, a ≤ b → f a ≤ f b

/-- A perfect elimination prefix stopping on T. -/
inductive Run (E : Rel V) : Finset V → Finset V → List ℕ → Prop
  | stop (T) : Run E T T []
  | step {S T x ds} (hx : x ∈ S) (hs : Clique E (nb E S x))
      (rest : Run E (S.erase x) T ds) :
      Run E S T ((nb E S x).card :: ds)

variable {ds : List ℕ}
lemma Run.sub (h : Run E S T ds) : T ⊆ S := by
  induction h with
  | stop => exact Subset.rfl
  | step _ _ _ ih => exact Subset.trans ih (erase_subset ..)

lemma Run.join {us : List ℕ} (h : Run E S T ds) (j : Run E T K us) :
    Run E S K (ds++us) := by
  induction h with
  | stop => exact j
  | step hx hs _ ih => exact .step hx hs (ih j)

lemma nb_eq_of_clique (h : Clique E S) (hx : x ∈ S) : nb E S x = S.erase x := by
  ext y
  simp only [mem_nb, mem_erase]
  exact ⟨fun ⟨h1,h2,_⟩ => ⟨h1,h2⟩, fun ⟨h1,h2⟩ => ⟨h1,h2,h hx h2 (Ne.symm h1)⟩⟩

lemma card_succ (hx : x ∈ S) : S.card = (S.erase x).card + 1 := by
  rw [card_erase_of_mem hx]
  have := card_pos.mpr ⟨x,hx⟩
  omega

lemma peelClique {S T : Finset V} (h : Clique E S) (sub : T ⊆ S) :
    ∃ a, Run E S T a ∧ ramp S.card = a ++ ramp T.card := by
  by_cases hh : S ⊆ T
  · have e := Subset.antisymm hh sub
    subst T
    exact ⟨[],.stop _,rfl⟩
  obtain ⟨x,hx,hxt⟩ := not_subset.mp hh
  have h' := h.sub (erase_subset x S)
  have sub' : T ⊆ S.erase x := fun y hy =>
    mem_erase.mpr ⟨fun he => hxt (he ▸ hy),sub hy⟩
  obtain ⟨a,hr,he⟩ := peelClique h' sub'
  refine ⟨_,.step hx (h.sub (Subset.trans (nb_sub E S x) (erase_subset ..))) hr,?_⟩
  rw [nb_eq_of_clique h hx, card_succ hx, ramp_succ, he]
  rfl
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

lemma finishClique (h : Clique E S) : Run E S ∅ (ramp S.card) := by
  obtain ⟨a,hr,he⟩ := peelClique h (empty_subset S)
  simp at he
  exact he.symm ▸ hr

/-- A vertex anticomplete to the prefix may stay in the graph until its end. -/
lemma Run.keep (h : Run E S T ds) (sy : Sym E) (hx : x ∉ S)
    (quiet : ∀ z ∈ S, E x z → z ∈ T) :
    Run E (insert x S) (insert x T) ds := by
  induction h with
  | stop => exact .stop _
  | @step U W z as hz hc _ ih =>
    have hzx : z ≠ x := fun e => hx (e ▸ hz)
    have no : ¬ E z x := by
      intro a
      have hw := quiet z hz (sy a)
      have ne := (mem_erase.mp (Run.sub (by assumption : Run E (U.erase z) W as) hw)).1
      exact ne rfl
    have eq : nb E (insert x U) z = nb E U z := by
      ext w
      by_cases hw : w = x
      · subst w; simp [no]
      · simp [hw]
    rw [← eq]
    apply Run.step (mem_insert_of_mem hz) (eq.symm ▸ hc)
    rw [erase_insert_of_ne hzx.symm]
    exact ih (fun hh => hx (mem_of_mem_erase hh)) (fun y hy => quiet y (mem_of_mem_erase hy))

/-- Re-root a perfect elimination order at an arbitrary prescribed final clique. -/
lemma root {S T : Finset V} {ds : List ℕ} (hr : Run E S ∅ ds) (sy : Sym E) (cl : Clique E T) (sub : T ⊆ S) :
    ∃ a, Run E S T a ∧ ∀ f, cost f ds = cost f a + cost f (ramp T.card) := by
  cases hr with
  | stop =>
    have he : T = ∅ := Subset.antisymm sub (empty_subset T)
    subst T; exact ⟨[],.stop _,by simp⟩
  | @step U W z us hz hc hrest =>
    by_cases ht : z ∈ T
    · let K := nb E S z
      obtain ⟨a,ha,ca⟩ := root hrest sy hc (nb_sub ..)
      have hk : z ∉ K := by simp [K]
      have r := ha.keep sy (x := z) (by simp) (fun y hy e =>
        mem_nb.mpr ⟨(mem_erase.mp hy).1,(mem_erase.mp hy).2,e⟩)
      rw [insert_erase hz] at r
      have large : Clique E (insert z K) := by
        intro i hi j hj ne
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
        · exact False.elim (ne rfl)
        · exact (mem_nb.mp hj).2.2
        · exact sy (mem_nb.mp hi).2.2
        · exact hc hi hj ne
      have st : T ⊆ insert z K := by
        intro i hi
        by_cases e : i = z
        · exact mem_insert.mpr (.inl e)
        · exact mem_insert_of_mem (mem_nb.mpr ⟨e,sub hi,cl ht hi (Ne.symm e)⟩)
      obtain ⟨b,hb,cb⟩ := peelClique large st
      refine ⟨a++b,r.join hb,fun f => ?_⟩
      rw [card_insert_of_not_mem hk,ramp_succ] at cb
      have e := congrArg (cost f) cb
      simp only [cost_cons,cost_app] at e ⊢
      rw [ca f]
      change f K.card + (cost f a + cost f (ramp K.card)) = _
      omega
    · have st : T ⊆ S.erase z := fun y hy => mem_erase.mpr ⟨fun e => ht (e ▸ hy),sub hy⟩
      obtain ⟨a,ha,ca⟩ := root hrest sy cl st
      exact ⟨_,.step hz hc ha,fun f => by rw [cost_cons,cost_cons,ca f,Nat.add_assoc]⟩
termination_by S.card
decreasing_by all_goals exact card_erase_lt_of_mem hz

end Chol

