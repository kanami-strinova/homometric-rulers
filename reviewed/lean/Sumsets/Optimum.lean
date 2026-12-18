import Assemble
import Mathlib.Data.Nat.Find

namespace Sumsets
open Finset
variable {N k n t : ℕ} {b : Bool}

lemma bound (h : Good b k N) : N ≤ k*k := by
  obtain ⟨A,B,_,ha,hb,_,hab,_⟩ := h
  let P := (A ×ˢ B).image fun p => p.1 + p.2
  have hs : (range N).image (Nat.cast : ℕ → ℤ) ⊆ P := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨a,h₁,c,h₂,e⟩ := hab u hu
    exact mem_image.mpr ⟨(a,c),mem_product.mpr ⟨h₁,h₂⟩,e⟩
  have hh := (card_le_card hs).trans card_image_le
  rwa [card_image_of_injective _ Nat.cast_injective, card_range, card_product,
    ha.2.2.2, hb.2.2.2] at hh

lemma zeroGood (b : Bool) (hk : 2 ≤ k) : Good b k 0 := by
  obtain ⟨A,_,hA⟩ := padLayer (A:=∅) (b:=b) (k:=k) (by simp [Sign]) (by simpa)
  exact ⟨A,A,A,hA,hA,hA,by simp [Cover],by simp [Cover],by simp [Cover]⟩

noncomputable def F (b : Bool) (k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Good b k) (k*k)

lemma optimal (b : Bool) (hk : 2 ≤ k) : Good b k (F b k) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (zeroGood b hk)

lemma F_le (b : Bool) (k : ℕ) : F b k ≤ k*k := by
  classical
  exact Nat.findGreatest_le _

lemma le_F (h : Good b k N) : N ≤ F b k := by
  classical
  exact Nat.le_findGreatest (bound h) h

lemma amplify (b : Bool) (hn : 2 ≤ n) (ht : 1 ≤ t) (hk : (n+1)*(t+1) ≤ k) :
    F b n * (t*t) ≤ F b k := by
  obtain ⟨X,Y,Z,⟨sx,hx,_,cx⟩,⟨sy,hy,_,cy⟩,⟨sz,_,_,cz⟩,xy,xz,yz⟩ := optimal b hn
  apply le_F
  exact liftAll ht sx sy sz hy hx xy xz yz
    (by rw [cx]; nlinarith) (by rw [cy]; nlinarith) (by rw [cz]; nlinarith)

#print axioms amplify
end Sumsets
