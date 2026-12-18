import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Sumsets
open Finset

abbrev PairAt (A B : Finset ℤ) (z : ℤ) := ∃ a ∈ A, ∃ b ∈ B, a+b=z
abbrev Cover (A B : Finset ℤ) (N : ℕ) := ∀ u ∈ range N, PairAt A B (u : ℤ)

/-- The Boolean flag controls whether all offsets must be nonnegative. -/
def Sign (b : Bool) (X : Finset ℤ) := b = true → ∀ x ∈ X, 0 ≤ x

def Layer (b : Bool) (k : ℕ) (A : Finset ℤ) :=
  Sign b A ∧ 0 ∈ A ∧ 1 ∈ A ∧ A.card = k

def Good (b : Bool) (k N : ℕ) :=
  ∃ A B C, Layer b k A ∧ Layer b k B ∧ Layer b k C ∧
    Cover A B N ∧ Cover A C N ∧ Cover B C N

def block (X : Finset ℤ) (t d m : ℕ) (p : ℤ) : Finset ℤ :=
  (X ×ˢ range m).image fun x => (↑(t*t : ℕ) : ℤ) * x.1 + ↑(d * x.2 : ℕ) + p

abbrev V (X : Finset ℤ) (t : ℕ) (p : ℤ) := block X t 1 (t+1) p
abbrev H (X : Finset ℤ) (t : ℕ) (p : ℤ) := block X t t t p
abbrev S (X : Finset ℤ) (t : ℕ) (p : ℤ) := block X t (t+1) t p

variable {A B C X Y Z : Finset ℤ} {N k t d m i u : ℕ} {x : ℤ} {b : Bool}

lemma mem_block (p : ℤ) (hx : x ∈ X) (hi : i < m) :
    (↑(t*t : ℕ) : ℤ) * x + ↑(d * i : ℕ) + p ∈ block X t d m p :=
  mem_image.mpr ⟨(x,i), mem_product.mpr ⟨hx,mem_range.mpr hi⟩, rfl⟩

lemma card_block (X : Finset ℤ) (t d m : ℕ) (p : ℤ) :
    (block X t d m p).card ≤ X.card * m := by
  unfold block
  exact card_image_le.trans (by simp)

lemma sign_block (h : Sign b X) (t d m : ℕ) : Sign b (block X t d m 0) := by
  intro hb a ha
  obtain ⟨⟨x,i⟩,hxi,rfl⟩ := mem_image.mp ha
  have hx := h hb x (mem_product.mp hxi).1
  dsimp
  positivity

lemma PairAt.swap {z : ℤ} (h : PairAt X Y z) : PairAt Y X z := by
  obtain ⟨a,ha,c,hc,hac⟩ := h
  exact ⟨c,hc,a,ha,(add_comm _ _).trans hac⟩

lemma Cover.mono (h : Cover X Y N) (ha : X ⊆ A) (hb : Y ⊆ B) : Cover A B N := by
  intro u hu
  obtain ⟨x,hx,y,hy,hxy⟩ := h u hu
  exact ⟨x,ha hx,y,hb hy,hxy⟩

lemma valid_div (hn : u < N*d) : u/d < N := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  exact (Nat.div_lt_iff_lt_mul hd).mpr hn

lemma coverV (hc : Cover X Y N) (ht : 1 ≤ t) (hd : t ≤ d) (hd' : d ≤ t+1)
    (p : ℤ) : Cover (V X t p) (block Y t d t (-p)) (N*(t*t)) := by
  intro u hu
  have hu' := mem_range.mp hu
  obtain ⟨x,hx,y,hy,hxy⟩ := hc _ (mem_range.mpr (valid_div hu'))
  let r := u % (t*t)
  have hr : r < t*t := Nat.mod_lt _ (by positivity)
  have hi : r % d < t+1 := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hd'
  have hj : r / d < t := valid_div (hr.trans_le (Nat.mul_le_mul_left t hd))
  refine ⟨_, mem_block (t:=t) (d:=1) p hx hi, _, mem_block (t:=t) (d:=d) (-p) hy hj, ?_⟩
  have ea : (↑(r % d) : ℤ) + ↑(d*(r/d)) = (r : ℤ) := by exact_mod_cast Nat.mod_add_div r d
  have eb : (r : ℤ) + ↑(t*t : ℕ) * ↑(u/(t*t)) = (u : ℤ) := by exact_mod_cast Nat.mod_add_div u (t*t)
  rw [one_mul]
  rw [← hxy] at eb; linarith

/-- H+S residues, possibly with a carry of one. -/
lemma residues (ht : 1 ≤ t) (hu : u < t*t) :
    ∃ i < t, ∃ j < t, t*i+(t+1)*j=u ∨ t*i+(t+1)*j=u+t*t := by
  let q := u/t
  let r := u%t
  have hq : q < t := valid_div hu
  have hr : r < t := Nat.mod_lt u ht
  have eq : r + t*q = u := Nat.mod_add_div u t
  by_cases h : r ≤ q
  · refine ⟨q-r,by omega,r,hr,Or.inl ?_⟩
    have e := congrArg (t * ·) (Nat.sub_add_cancel h)
    nlinarith
  · refine ⟨q+t-r,by omega,r,hr,Or.inr ?_⟩
    have e := congrArg (t * ·) (Nat.sub_add_cancel (le_trans hr.le (Nat.le_add_left t q)))
    nlinarith

lemma coverHSAt (hc : Cover Y Z N) (ht : 1 ≤ t) (p : ℤ)
    (hlo : t*t ≤ u) (hhi : u < N*(t*t)) :
    PairAt (H Y t p) (S Z t p) ((u : ℤ)+p+p) := by
  let m := u/(t*t)
  let r := u%(t*t)
  have hm : m < N := valid_div hhi
  have hm' : 1 ≤ m := (Nat.le_div_iff_mul_le (by positivity : 0 < t*t)).mpr (by simpa)
  have hr : r < t*t := Nat.mod_lt _ (by positivity)
  obtain ⟨i,hi,j,hj,hs⟩ := residues ht hr
  have ex : ∃ a < N, (t*t)*a + (t*i+(t+1)*j) = u := by
    have eq : r + (t*t)*m = u := Nat.mod_add_div u (t*t)
    rcases hs with h|h
    · exact ⟨m,hm,by omega⟩
    · refine ⟨m-1,by omega,?_⟩
      have e := congrArg ((t*t) * ·) (Nat.sub_add_cancel hm')
      nlinarith
  obtain ⟨a,ha,e⟩ := ex
  obtain ⟨y,hy,z,hz,hyz⟩ := hc a (mem_range.mpr ha)
  refine ⟨_,mem_block (t:=t) (d:=t) p hy hi,_,mem_block (t:=t) (d:=t+1) p hz hj,?_⟩
  have ec : (↑(t*t : ℕ) : ℤ) * ↑a + (↑(t*i : ℕ)+↑((t+1)*j : ℕ)) = (u : ℤ) := by exact_mod_cast e
  rw [← hyz] at ec; linarith

end Sumsets
