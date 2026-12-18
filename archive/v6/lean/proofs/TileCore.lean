import Blueprint

open Finset DirectPair Digits
open scoped Classical
noncomputable section

namespace Pack.Stamp

def Kind (P j : ℤ) : Prop :=
  (∃ J : ℤ, 0 ≤ J ∧ J < 60 ∧ P=High.first J ∧ j=0) ∨
  (∃ x ∈ High.label, P=High.second x (Clean.idx x) ∧ 0 ≤ j ∧ j < 12)

def core (P : ℤ) : Prop :=
  (∃ J : ℤ, 0 ≤ J ∧ J < 60 ∧ P=7581*J) ∨
  P=453601 ∨ P=461162 ∨ P=468725 ∨ P=476295 ∨ P=483857

lemma secondList {x : ℤ} (hx : x ∈ High.label) :
    let P := High.second x (Clean.idx x)
    P=453601 ∨ P=461162 ∨ P=468725 ∨ P=476295 ∨ P=483857 := by
  simp only [High.label,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num [High.second,Clean.idx]

lemma classify {P j : ℤ} (h : Kind P j) : core P ∧ 0 ≤ j ∧ j < 12 := by
  rcases h with ⟨J,l,u,rfl,rfl⟩ | ⟨x,hx,rfl,l,u⟩
  · exact ⟨Or.inl ⟨J,l,u,by unfold High.first; omega⟩, by norm_num, by norm_num⟩
  · exact ⟨Or.inr (secondList hx),l,u⟩

lemma coreBound {P : ℤ} (h : core P) : 0 ≤ P ∧ P ≤ 483857 := by
  rcases h with ⟨J,l,u,rfl⟩ | h <;> omega

lemma sep {P Q : ℤ} (hp : core P) (hq : core Q)
    (l : -1300 < P-Q) (u : P-Q < 1300) : P=Q := by
  rcases hp with ⟨J,hj,hj',rfl⟩ | hp <;>
    rcases hq with ⟨K,hk,hk',rfl⟩ | hq <;> omega

lemma distinct {P Q k : ℤ} (hp : core P) (hq : core Q)
    (e : P-Q=1260*k) : P=Q := by
  rcases hp with ⟨J,hj,hj',rfl⟩ | hp <;>
    rcases hq with ⟨K,hk,hk',rfl⟩ | hq <;> omega

def rawLabels : Finset ℤ := (Margins.seg 29031432).filter fun i =>
  ∃ P j, Kind P j ∧ i=60*P+j

lemma rawSpec {i : ℤ} : i ∈ rawLabels ↔ ∃ P j, Kind P j ∧ i=60*P+j := by
  simp only [rawLabels,mem_filter, Margins.mem_seg]
  constructor
  · exact And.right
  · rintro ⟨P,j,h,rfl⟩
    have b := classify h
    have := coreBound b.1
    exact ⟨by omega,P,j,h,rfl⟩

theorem labelsExist : ∃ J : Finset ℤ, ∀ i, i ∈ J ↔ ∃ P j, Kind P j ∧ i=60*P+j :=
  ⟨rawLabels,fun _ => rawSpec⟩

def labels := Classical.choose labelsExist
lemma labelSpec {i : ℤ} : i ∈ labels ↔ ∃ P j, Kind P j ∧ i=60*P+j :=
  Classical.choose_spec labelsExist i

lemma spanLabels : Span labels 29031431 := by
  refine ⟨labelSpec.mpr ⟨High.first 0,0,Or.inl ⟨0,by norm_num,by norm_num,rfl,rfl⟩,
      by norm_num [High.first]⟩,labelSpec.mpr ⟨High.second 17 (Clean.idx 17),11,
      Or.inr ⟨17,by simp [High.label],rfl,by norm_num,by norm_num⟩,
      by norm_num [High.second,Clean.idx]⟩,?_⟩
  intro a h
  obtain ⟨P,j,hP,rfl⟩ := labelSpec.mp h
  have b := classify hP
  have := coreBound b.1
  omega

lemma injLabel (a : ℤ) (ha : a ∈ labels) (b : ℤ) (hb : b ∈ labels)
    (e : a%75600=b%75600) : a=b := by
  obtain ⟨P,j,h,rfl⟩ := labelSpec.mp ha
  obtain ⟨Q,k,h',rfl⟩ := labelSpec.mp hb
  have p := classify h
  have q := classify h'
  have := distinct (k:=(60*P+j)/75600-(60*Q+k)/75600) p.1 q.1 (by omega)
  omega

lemma nearLabel (a : ℤ) (ha : a ∈ labels) (b : ℤ) (hb : b ∈ labels)
    (l : -75600<a-b) (u : a-b<75600) : -12<a-b ∧ a-b<12 := by
  obtain ⟨P,j,h,rfl⟩ := labelSpec.mp ha
  obtain ⟨Q,k,h',rfl⟩ := labelSpec.mp hb
  have p := classify h
  have q := classify h'
  have := sep p.1 q.1 (by omega) (by omega)
  omega

def letter (D : ℕ) (i : ℤ) := if i < 27216060 then Filler.F D else Filler.G

lemma letterOpt (D : ℕ) (i : ℤ) : letter D i = Filler.F D ∨ letter D i = Filler.G := by
  unfold letter
  split <;> simp

lemma kindType {D : ℕ} {P j f : ℤ} (h : Kind P j) :
    f ∈ letter D (60*P+j) → Clean.Group D P j f := by
  unfold letter
  rcases h with ⟨J,l,u,rfl,rfl⟩|⟨x,hx,rfl,l,u⟩
  · rw [if_pos (by unfold High.first; omega)]
    exact fun hf => Or.inl ⟨J,l,u,rfl,rfl,hf⟩
  · have := secondList hx
    dsimp only at this
    rw [if_neg (by omega)]
    exact fun hf => Or.inr ⟨x,hx,rfl,l,u,hf⟩

lemma kindOf {D : ℕ} {P j f : ℤ} (h : Clean.Group D P j f) :
    Kind P j ∧ f ∈ letter D (60*P+j) := by
  unfold letter
  rcases h with ⟨J,l,u,rfl,rfl,hf⟩|⟨x,hx,rfl,l,u,hf⟩
  · rw [if_pos (by unfold High.first; omega)]
    exact ⟨Or.inl ⟨J,l,u,rfl,rfl⟩, hf⟩
  · have := secondList hx
    dsimp only at this
    rw [if_neg (by omega)]
    exact ⟨Or.inr ⟨x,hx,rfl,l,u⟩, hf⟩

def top (D n : ℕ) := digits n labels (letter D)

lemma topSpec {D n : ℕ} {x : ℤ} :
    x ∈ top D n ↔ ∃ P j f : ℤ, Clean.Group D P j f ∧ x=(n:ℤ)*(60*P+j)+f := by
  constructor
  · intro h
    obtain ⟨i,hi,f,hf,rfl⟩ := mem_digits.mp h
    obtain ⟨P,j,hp,rfl⟩ := labelSpec.mp hi
    exact ⟨P,j,f,kindType hp hf,rfl⟩
  · rintro ⟨P,j,f,h,rfl⟩
    obtain ⟨k,t⟩ := kindOf h
    exact mem_digits.mpr ⟨_,labelSpec.mpr ⟨P,j,k,rfl⟩,f,t,rfl⟩

lemma start {D n : ℕ} : Filler.F D ⊆ top D n := by
  intro f hf
  exact topSpec.mpr ⟨High.first 0,0,f,Or.inl ⟨0,by norm_num,by norm_num,rfl,rfl,hf⟩,
    by simp [High.first]⟩

lemma finish {D n : ℕ} (j : ℤ) (l : 0 ≤ j) (u : j < 12) (γ : ℤ) (hg : γ ∈ Filler.G) :
    v n-((n:ℤ)*j+3-γ) ∈ top D n := by
  refine topSpec.mpr ⟨High.second 17 (Clean.idx 17),11-j,γ,Or.inr ⟨17,
    by simp [High.label],rfl,by omega,by omega,hg⟩,?_⟩
  norm_num [v,High.second,Clean.idx]
  ring

lemma topSpan {D n : ℕ} (hn : 100*D ≤ n) : Span (top D n) (v n) := by
  refine ⟨start (by simp [Filler.F]),?_,?_⟩
  · simpa using finish (D:=D) (n:=n) 0 (by norm_num) (by norm_num) 3 (by simp [Filler.G])
  · intro x hx
    obtain ⟨i,hi,f,hf,rfl⟩ := mem_digits.mp hx
    obtain ⟨li,ui⟩ := spanLabels.2.2 i hi
    have low := mul_nonneg (Int.natCast_nonneg n) li
    have high := mul_le_mul_of_nonneg_left ui (Int.natCast_nonneg n)
    unfold letter at hf
    unfold v
    split at hf
    · have := offset_bound hf
      have h := mul_le_mul_of_nonneg_left (show i ≤ 29031430 by omega) (Int.natCast_nonneg n)
      omega
    · simp only [Filler.G,mem_insert,mem_singleton] at hf
      omega

#print axioms injLabel
#print axioms nearLabel
#print axioms topSpan
end Pack.Stamp

