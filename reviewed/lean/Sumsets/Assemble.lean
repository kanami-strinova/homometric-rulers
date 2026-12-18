import Blocks
namespace Sumsets
open Finset

variable {A B C X Y Z : Finset ℤ} {N k t : ℕ} {b : Bool}

lemma pad (h : Sign b A) (hc : A.card ≤ k) :
    ∃ A' : Finset ℤ, A ⊆ A' ∧ Sign b A' ∧ A'.card = k := by
  let D := (range k).image (Nat.cast : ℕ → ℤ)
  have hd : D.card = k := by
    rw [show D = _ from rfl, card_image_of_injective _ Nat.cast_injective, card_range]
  obtain ⟨A',ha,ha',he⟩ := exists_subsuperset_card_eq (subset_union_left (s₁:=A) (s₂:=D)) hc
    (hd ▸ card_le_card (show D ⊆ A ∪ D from subset_union_right))
  refine ⟨A',ha,?_,he⟩
  intro hb x hx
  rcases mem_union.mp (ha' hx) with h₁|h₂
  · exact h hb x h₁
  · obtain ⟨n,_,rfl⟩ := mem_image.mp h₂
    positivity

lemma padLayer (h : Sign b A) (hc : A.card + 2 ≤ k) :
    ∃ A', A ⊆ A' ∧ Layer b k A' := by
  have h' : Sign b (insert 0 (insert 1 A)) := by
    intro hb x hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact le_rfl
    · decide
    · exact h hb x hx
  obtain ⟨A',ha,ha',he⟩ := pad (k:=k) h' (by
    have h₁ := card_insert_le (0 : ℤ) (insert 1 A)
    have h₂ := card_insert_le (1 : ℤ) A
    omega)
  exact ⟨A',fun x hx => ha (by simp [hx]),ha',ha (by simp),ha (by simp),he⟩

lemma assemble (ha : Sign b A) (hb : Sign b B) (hc : Sign b C)
    (ka : A.card+2 ≤ k ∨ (A.card ≤ k ∧ 0 ∈ A ∧ 1 ∈ A)) (kb : B.card+2 ≤ k) (kc : C.card+2 ≤ k)
    (ab : Cover A B N) (ac : Cover A C N) (bc : Cover B C N) : Good b k N := by
  have e : ∃ A', A ⊆ A' ∧ Layer b k A' := by
    rcases ka with ka|⟨ka,h0,h1⟩
    · exact padLayer ha ka
    · obtain ⟨A',hs,hs',he⟩ := pad ha ka
      exact ⟨A',hs,hs',hs h0,hs h1,he⟩
  obtain ⟨A',hA,lA⟩ := e
  obtain ⟨B',hB,lB⟩ := padLayer hb kb
  obtain ⟨C',hC,lC⟩ := padLayer hc kc
  exact ⟨A',B',C',lA,lB,lC,ab.mono hA hB,ac.mono hA hC,bc.mono hB hC⟩

lemma liftAll (ht : 1 ≤ t) (hx : Sign b X) (hy : Sign b Y) (hz : Sign b Z) (h0 : 0 ∈ Y)
    (h0x : 0 ∈ X) (xy : Cover X Y N) (xz : Cover X Z N) (yz : Cover Y Z N)
    (kx : X.card * (t+1) ≤ k) (ky : Y.card * t + 2 ≤ k) (kz : Z.card * t + (t+1) + 2 ≤ k) :
    Good b k (N*(t*t)) := by
  let E := V {0} t 0
  have hs : Sign b E := sign_block (X:={0}) (by intro _ z hz; simp at hz; omega) _ _ _
  have hs' : Sign b (S Z t 0 ∪ E) := by
    intro hb x h
    rcases mem_union.mp h with h|h
    · exact sign_block hz _ _ _ hb x h
    · exact hs hb x h
  refine assemble (sign_block hx t 1 (t+1)) (sign_block hy t t t) hs'
    (Or.inr ⟨(card_block _ _ _ _ _).trans kx, ?_, ?_⟩)
    (by exact Nat.le_trans (Nat.add_le_add_right (card_block _ _ _ _ _) _) ky) ?_ ?_ ?_ ?_
  · simpa using mem_block (t:=t) (d:=1) (m:=t+1) (i:=0) 0 h0x (by omega)
  · simpa using mem_block (t:=t) (d:=1) (m:=t+1) (i:=1) 0 h0x (by omega)
  · have he : E.card ≤ t+1 := by simpa using card_block {0} t 1 (t+1) 0
    have h' : (S Z t 0 ∪ E).card ≤ Z.card*t + (t+1) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_block _ _ _ _ _) he)
    omega
  · simpa only [neg_zero] using coverV xy ht le_rfl (by omega) 0
  · have hv : Cover (V X t 0) (S Z t 0) (N*(t*t)) := by
      simpa only [neg_zero] using coverV xz ht (d:=t+1) (by omega) le_rfl 0
    exact hv.mono (Subset.refl _) subset_union_left
  · intro u hu
    by_cases h : t*t ≤ u
    · have hz' : PairAt (H Y t 0) (S Z t 0) (u:ℤ) := by
        simpa only [add_zero] using coverHSAt yz ht 0 h (mem_range.mp hu)
      obtain ⟨x,hx',y,hy',e⟩ := hz'
      exact ⟨x,hx',y,mem_union_left _ hy',e⟩
    · have c : Cover {0} Y 1 := by
        intro z hz'
        have : z = 0 := by have := mem_range.mp hz'; omega
        exact ⟨0,by simp,0,h0,by simp [this]⟩
      have hv : Cover E (H Y t 0) (1*(t*t)) := by
        simpa only [neg_zero] using coverV c ht le_rfl (by omega) 0
      obtain ⟨x,hx',y,hy',e⟩ := (hv u (mem_range.mpr (by omega))).swap
      exact ⟨x,hx',y,mem_union_right _ hy',e⟩

lemma liftSigned (ht : 1 ≤ t) (p : ℤ) (hp : p+p = ↑(t*t : ℕ))
    (xy : Cover X Y N) (xz : Cover X Z N) (yz : Cover Y Z (N+1))
    (kx : X.card * (t+1) + 2 ≤ k) (ky : Y.card * t + 2 ≤ k) (kz : Z.card * t + 2 ≤ k) :
    Good false k (N*(t*t)) := by
  refine assemble (A:=V X t p) (B:=H Y t (-p)) (C:=S Z t (-p))
    (by simp [Sign]) (by simp [Sign]) (by simp [Sign])
    (Or.inl ((Nat.add_le_add_right (card_block _ _ _ _ _) _).trans kx))
    ((Nat.add_le_add_right (card_block _ _ _ _ _) _).trans ky)
    ((Nat.add_le_add_right (card_block _ _ _ _ _) _).trans kz)
    (coverV xy ht le_rfl (by omega) p) (coverV xz ht (by omega) le_rfl p) ?_
  intro u hu
  have hu' := mem_range.mp hu
  have hb : u+t*t < (N+1)*(t*t) := by rw [Nat.add_mul,one_mul]; omega
  have eq : (↑(u+t*t : ℕ) : ℤ)+ -p + -p = ↑u := by rw [Nat.cast_add]; omega
  rw [← eq]
  exact coverHSAt yz ht _ (by omega) hb

end Sumsets
