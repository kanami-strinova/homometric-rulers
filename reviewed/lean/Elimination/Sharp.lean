import Loss
import Optimal
open Finset
open scoped Classical
noncomputable section
namespace Chol
variable {V : Type} [DecidableEq V] {S X : Finset V} {v w : V} {G : Rel V}
variable {ds : List ℕ} {r d : ℕ}

lemma cliqueTrace (p : Play G S ds) (c : Clique G S) : ds = ramp S.card := by
  induction p with
  | nil => rfl
  | @step H T x ts hx _ ih =>
    have cl : Clique (elim H x) (T.erase x) :=
      fun _ a _ b n => .inl (c (mem_of_mem_erase a) (mem_of_mem_erase b) n)
    rw [ih cl,nb_eq_of_clique c hx,card_succ hx,ramp_succ]

lemma cliquePlay (c : Clique G S) : Play G S (ramp S.card) := by
  obtain ⟨_,p,_⟩ := (finishClique c).realize (E:=G) (fun _ _ _ _ _ => id)
  exact cliqueTrace p c ▸ p

/-- A clique on 0,...,d-1 and an extra vertex d adjacent to 0,...,r.
    Loops are ignored, as in the entire development. -/
def exampleRel (d r : ℕ) : Rel ℕ := fun i j => (i=d → j≤r) ∧ (j=d → i≤r)

/-- Every choice 0 ≤ r < d attains the partial-fan bound. The forced
    first vertex is 0, the exceptional neighbor is d. -/
theorem sharp (h : r < d) :
    let G := exampleRel d r
    let S := range (d+1)
    let X := (range (r+1)).erase 0
    Sym G ∧ 0 ∈ S ∧ d ∈ nb G S 0 ∧ (nb G S 0).card = d ∧
    Clique G ((nb G S 0).erase d) ∧ X ⊆ (nb G S 0).erase d ∧ X.card = r ∧
    Fan G S X 0 d (fun i => {i}) ∧ (nb G (S.erase 0) d).card = r ∧
    Play G S ((r+1) :: ramp d) ∧
    (∀ f, Inc f → Best f G S ((r+1) :: ramp d)) ∧
    Play (elim G 0) (S.erase 0) (ramp d) ∧
    (∀ t, Play (elim G 0) (S.erase 0) t → t = ramp d) ∧
    Play G S (d :: ramp d) := by
  intro G S X
  have sy : Sym G := fun _ _ e => e.symm
  have hv : 0 ∈ S := by simp [S]
  have hw : d ∈ S := by simp [S]
  have z : 0 ≠ d := by omega
  have un : nb G S 0 = S.erase 0 := by
    ext i
    simp [G,exampleRel,z]
  have wd : d ∈ nb G S 0 := by rw [un]; exact mem_erase.mpr ⟨z.symm,hw⟩
  have n : (S.erase 0).card = d := by rw [card_erase_of_mem hv]; simp [S]
  have nd : (nb G S 0).card = d := by rw [un,n]
  have nr : X.card = r := by
    unfold X; rw [card_erase_of_mem (by simp)]; simp
  have cw : Clique G (S.erase d) := by
    intro i hi j hj _
    simp [G,exampleRel,(mem_erase.mp hi).1,(mem_erase.mp hj).1]
  have cv : Clique G ((nb G S 0).erase d) :=
    cw.sub (fun _ hi => mem_erase.mpr ⟨(mem_erase.mp hi).1,(mem_nb.mp (mem_erase.mp hi).2).2.1⟩)
  have sub : X ⊆ (nb G S 0).erase d := by
    rw [un]
    intro i hi
    simp only [X,mem_erase,mem_range] at hi
    simp only [S,mem_erase,mem_range]
    omega
  have fan : Fan G S X 0 d (fun i => {i}) := by
    refine ⟨?_,fun _ _ => mem_singleton_self _,?_,fun i _ => connOne G i,?_,?_⟩
    · exact fun _ e => singleton_subset_iff.mpr (mem_nb.mp (mem_erase.mp (sub e)).2).2.1
    · intro i hi
      simp only [X,mem_erase,mem_range] at hi
      simp only [mem_singleton]; omega
    · intro i _ j _ n a t
      rwa [mem_singleton.mp t,mem_singleton]
    · intro i hi
      simp only [X,mem_erase,mem_range] at hi
      exact ⟨i,mem_singleton_self _,fun _ => by omega,fun _ => by omega⟩
  have nw : nb G S d = range (r+1) := by
    ext i
    simp only [mem_nb,S,mem_range,G,exampleRel]
    constructor
    · intro t; have := t.2.2.1 trivial; omega
    · intro t; exact ⟨by omega,by omega,fun _ => by omega,fun _ => by omega⟩
  have nwd : nb G (S.erase 0) d = X := by
    rw [show X = (nb G S d).erase 0 by rw [nw]]
    ext; simp only [mem_nb,mem_erase]; tauto
  have cv' : Clique (elim G 0) (S.erase 0) := by
    intro i hi j hj _
    rw [← un] at hi hj
    exact .inr ⟨(mem_nb.mp hi).2.2,(mem_nb.mp hj).2.2⟩
  have cw' : Clique (elim G d) (S.erase d) := fun _ a _ b e => .inl (cw a b e)
  have tail := cliquePlay cv'
  rw [n] at tail
  have start := Play.step hv tail
  rw [nd] at start
  have win := Play.step hw (cliquePlay cw')
  rw [nw,card_range,card_erase_of_mem hw,show S.card = d+1 by simp [S],Nat.add_sub_cancel] at win
  refine ⟨sy,hv,wd,nd,cv,sub,nr,fan,nwd ▸ nr,win,?_,tail,fun _ ht => (cliqueTrace ht cv').trans
    (congrArg ramp n),start⟩
  intro f hf t ht
  obtain ⟨_,_,q,c⟩ := partialFan sy hv wd cv sub fan ht
  have l := c f hf
  rw [cliqueTrace q cv',n,nd,nr,cost_cons] at l
  rw [cost_cons]
  omega
#print axioms sharp
end Chol

