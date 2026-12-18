import Frontier
import Together
open Finset
namespace Chol.Cert
open Pareto

/-- Row masks are compact finite certificates. The semantics still use Play. -/
abbrev Rows := ℕ → ℕ
def edge (g : Rows) : Rel ℕ := fun x y => (g x).testBit y = true
def step (g : Rows) (x : ℕ) : Rows :=
  fun i => if (g x).testBit i then g i ||| g x else g i

lemma step_ok (g : Rows) (x : ℕ) : edge (step g x) = elim (edge g) x := by
  funext i j
  unfold step edge elim
  by_cases h : (g x).testBit i = true <;> simp [h, Nat.testBit_or]

def row (g : Rows) (x : ℕ) (l : List ℕ) := l.filter ((g x).testBit ·)

def trace (g : Rows) : List ℕ → List ℕ
  | [] => []
  | x :: l => (row g x l).length :: trace (step g x) l

lemma trace_step (g : Rows) (x : ℕ) (l : List ℕ) (h : (x::l).Nodup) :
    (nb (edge g) (x::l).toFinset x).card = (row g x l).length ∧
    (x::l).toFinset.erase x = l.toFinset := by
  obtain ⟨ne, nd⟩ := List.nodup_cons.mp h
  have er : (x::l).toFinset.erase x = l.toFinset := by
    rw [List.toFinset_cons, erase_insert (by simpa using ne)]
  refine ⟨?_,er⟩
  have ce : nb (edge g) (x::l).toFinset x = (row g x l).toFinset := by
    ext i
    simp [nb,er,row,edge]
    rintro _ hi rfl
    exact ne hi
  rw [ce, row, List.toFinset_card_of_nodup (nd.filter _)]

lemma trace_ok (g : Rows) (l : List ℕ) (h : l.Nodup) :
    Play (edge g) l.toFinset (trace g l) := by
  induction l generalizing g with
  | nil => exact .nil _
  | cons x l ih =>
    obtain ⟨e,t⟩ := trace_step g x l h
    rw [trace, ← e]
    apply Play.step (by simp)
    rw [← step_ok, t]
    exact ih _ (List.nodup_cons.mp h).2

def Ordered (n : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.length = n ∧ l.all (fun x => x < n) = true

lemma ordered {n : ℕ} {l : List ℕ} (h : Ordered n l) : l.toFinset = range n := by
  refine eq_of_subset_of_card_le (fun x hx => mem_range.mpr ?_) ?_
  · simpa using List.all_eq_true.mp h.2.2 x (List.mem_toFinset.mp hx)
  rw [List.toFinset_card_of_nodup h.1,card_range,h.2.1]

/-- Any certified order gives both the actual play and the port condition
    with that exact trace, not just a chordal upper bound. -/
theorem port {g : Rows} {n x : ℕ} {l : List ℕ}
    (s : Sym (edge g)) (h : Ordered n (x::l)) :
    Play (edge g) (range n) (trace g (x::l)) ∧
    ∃ P, Port (edge g) P ((range n).erase x) (nb (edge g) (range n) x) x
      (trace g (x::l)) := by
  rw [← ordered h]
  refine ⟨trace_ok g _ h.1,?_⟩
  obtain ⟨e,t⟩ := trace_step g x l h.1
  have hx : x ∈ (x::l).toFinset := by simp
  have hr := trace_ok (step g x) l (List.nodup_cons.mp h.1).2
  rw [step_ok, ← t] at hr
  obtain ⟨K,sK,sub,cl,r⟩ := startPort s hx hr
  rw [trace, ← e]
  exact ⟨K,sK,by rw [insert_erase hx]; exact sub,cl,by rw [insert_erase hx]; exact r⟩

def data (l : List ℕ) : Rows := fun x => l.getD x 0
def checkSym (l : List ℕ) : Bool :=
  l.all (fun a => a < 2^l.length) &&
  (List.range l.length).all (fun i => (List.range l.length).all (fun j =>
     (!(data l i).testBit j) || (data l j).testBit i))

lemma sym {l : List ℕ} (hc : checkSym l = true) : Sym (edge (data l)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hc
  intro i j hij
  have hi : i < l.length := by
    by_contra! no
    simp [edge, data, List.getD_eq_getElem?_getD, List.getElem?_eq_none no] at hij
  have hj : j < l.length := by
    by_contra! no
    have hl : data l i < 2^l.length := by
      simpa [data,List.getD_eq_getElem?_getD,hi] using
        List.all_eq_true.mp a l[i] (List.getElem_mem hi)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) no))).symm.trans hij)
  have he := List.all_eq_true.mp (List.all_eq_true.mp b i (List.mem_range.mpr hi))
      j (List.mem_range.mpr hj)
  unfold edge at hij ⊢
  simpa [hij] using he

#print axioms port
#print axioms sym
end Chol.Cert

