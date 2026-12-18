import ReplayBlock
open Finset
namespace Chol.Cert

def path (g : Rows) (n y : ℕ) : ℕ → List ℕ → Bool
  | x, [] => (g x).testBit y
  | x, z::l => decide (z<n) && (g x).testBit z && path g n y z l

def avoid (D : Finset ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x ∉ D

lemma path_iff {g : Rows} {n y : ℕ} {p : ℕ → Prop} {D : Finset ℕ}
    (sg : Sym (edge g))
    (l : ∀ a ∈ range n \ D, ∀ b ∈ range n \ D, edge g a b → p a → p b)
    (hy : y ∈ range n \ D) (x : ℕ) (hx : x ∈ range n \ D)
    (a : List ℕ) (h : path g n y x a = true) (ok : avoid D a) :
    p x ↔ p y := by
  induction a generalizing x with
  | nil => exact ⟨l x hx y hy h, l y hy x hx (sg h)⟩
  | cons z a ih =>
    simp only [path, Bool.and_eq_true, decide_eq_true_eq] at h
    have hz := mem_sdiff.mpr ⟨mem_range.mpr h.1.1,ok z (by simp)⟩
    exact Iff.trans ⟨l x hx z hz h.1.2, l z hz x hx (sg h.1.2)⟩
      (ih z hz h.2 (fun i hi => ok i (List.mem_cons_of_mem _ hi)))

lemma one_of_three {a b c : List ℕ} {D : Finset ℕ} (hd : D.card < 3)
    (ab : a.Disjoint b) (ac : a.Disjoint c) (bc : b.Disjoint c) :
    avoid D a ∨ avoid D b ∨ avoid D c := by
  by_contra h
  unfold avoid at h
  push_neg at h
  obtain ⟨⟨x,xa,xd⟩,⟨y,yb,yd⟩,z,zc,zd⟩ := h
  have xy := List.disjoint_iff_ne.mp ab x xa y yb
  have xz := List.disjoint_iff_ne.mp ac x xa z zc
  have yz := List.disjoint_iff_ne.mp bc y yb z zc
  have hsub : ({x,y,z} : Finset ℕ) ⊆ D := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> assumption
  have size : ({x,y,z} : Finset ℕ).card = 3 := by
    rw [card_insert_of_not_mem (by simp [xy,xz]),card_insert_of_not_mem (by simp [yz])]
    simp
  have hle := card_le_card hsub
  omega

abbrev Triple := List ℕ × List ℕ × List ℕ
def checks (g : Rows) (n y x : ℕ) (t : Triple) : Bool :=
  x == y ||
  (path g n y x t.1 && path g n y x t.2.1 && path g n y x t.2.2 &&
  t.1.all (fun z => z ∉ t.2.1) && t.1.all (fun z => z ∉ t.2.2) &&
  t.2.1.all (fun z => z ∉ t.2.2))

lemma disj {a b : List ℕ} (h : a.all (fun z => z ∉ b) = true) : a.Disjoint b :=
  List.disjoint_left.mpr (fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx))

def verify (g : Rows) (n : ℕ) (W : ℕ → ℕ → Triple) : Bool :=
  (List.range 3).all (fun y =>
    (List.range n).all (fun x => checks g n y x (W y x)))

theorem three {g : Rows} {n : ℕ} (hn : 3 ≤ n) (sg : Sym (edge g))
    (W : ℕ → ℕ → Triple) (h : verify g n W = true) : KConn (edge g) (range n) 3 := by
  intro D hd p l
  obtain ⟨y,hy⟩ : (range 3 \ D).Nonempty := sdiff_nonempty.mpr (fun hs => by
    have e := card_le_card hs
    rw [card_range] at e
    omega)
  obtain ⟨yn,yd⟩ := mem_sdiff.mp hy
  have hy' : y ∈ range n \ D := mem_sdiff.mpr
    ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp yn) hn),yd⟩
  have rel (x : ℕ) (hx : x ∈ range n \ D) : p x ↔ p y := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp h y
      (List.mem_range.mpr (mem_range.mp yn))) x (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hx).1))
    simp only [checks,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at hh
    rcases hh with rfl|⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,ab⟩,ac⟩,bc⟩
    · rfl
    rcases one_of_three hd (disj ab) (disj ac) (disj bc) with u|u|u
    · exact path_iff sg l hy' x hx _ ha u
    · exact path_iff sg l hy' x hx _ hb u
    · exact path_iff sg l hy' x hx _ hc u
  exact fun a ha b hb pa => (rel b hb).mpr ((rel a ha).mp pa)

#print axioms three
end Chol.Cert
