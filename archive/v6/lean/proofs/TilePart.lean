import TileCore

open Finset DirectPair Digits
open scoped Classical
noncomputable section

namespace Pack.Stamp

variable {M D n : ℕ} {R S : Finset (Filler.Coord D)}

lemma lengthEq (size : n=100*D*M^4) : Digits.n D (M^4)=(n:ℤ) := by
  rw [size]
  unfold Digits.n Digits.p
  push_cast
  rfl

lemma room (H : Good M D R S) (size : n=100*D*M^4) : 0 < (n:ℤ) ∧ 100*D ≤ n := by
  have := H.big
  have := H.eq
  have hm : 1 ≤ M^4 := Nat.one_le_pow 4 M (by omega)
  rw [size]
  have : 100*D*1 ≤ 100*D*M^4 := Nat.mul_le_mul_left _ hm
  omega

lemma rangeSum (H : Good M D R S) (size : n=100*D*M^4)
    {b f : ℤ} (hb : Rfull M (M^4) R b ∨ Sfull M (M^4) S b)
    (hf : f ∈ Filler.F D ∨ f ∈ Filler.G) : 0 ≤ b+f ∧ b+f < n := by
  rw [← lengthEq size]
  exact High.offset_range H hb hf

lemma rawRange (H : Good M D R S) (size : n=100*D*M^4) {b : ℤ}
    (hb : Rfull M (M^4) R b ∨ Sfull M (M^4) S b) : 0 ≤ b ∧ b < n := by
  simpa using rangeSum H size hb (Or.inr (show (0:ℤ) ∈ Filler.G by simp [Filler.G]))

def red (M n : ℕ) (R : Finset (Filler.Coord D)) := (Margins.seg (1100*n)).filter fun x =>
  ∃ y ∈ High.label, ∃ b, Rfull M (M^4) R b ∧ x=60*(n:ℤ)*y+b

def blue (M n : ℕ) (S : Finset (Filler.Coord D)) := (Margins.seg (1100*n)).filter fun x =>
  ∃ s, Sfull M (M^4) S s ∧ ∃ i : ℤ, 0 ≤ i ∧ i < 5 ∧ x=s+(n:ℤ)*12*i

lemma redIn (H : Good M D R S) (size : n=100*D*M^4)
    (y : ℤ) (hy : y ∈ High.label) (b : ℤ) (hb : Rfull M (M^4) R b) :
    60*(n:ℤ)*y+b ∈ red M n R := by
  have := rawRange H size (Or.inl hb)
  have yn := High.label_bounds hy
  have l := mul_le_mul_of_nonneg_left yn.1 (Int.natCast_nonneg n)
  have u := mul_le_mul_of_nonneg_left yn.2 (Int.natCast_nonneg n)
  exact mem_filter.mpr ⟨Margins.mem_seg.mpr (by constructor <;> linarith),y,hy,b,hb,rfl⟩

lemma blueIn (H : Good M D R S) (size : n=100*D*M^4)
    (s : ℤ) (hs : Sfull M (M^4) S s) (i : ℤ) (l : 0 ≤ i) (u : i < 5) :
    s+(n:ℤ)*12*i ∈ blue M n S := by
  have := rawRange H size (Or.inr hs)
  have ll := mul_nonneg (Int.natCast_nonneg n) l
  have uu := mul_le_mul_of_nonneg_left u.le (Int.natCast_nonneg n)
  exact mem_filter.mpr ⟨Margins.mem_seg.mpr (by constructor <;> linarith),s,hs,i,l,u,rfl⟩

lemma sumRange (H : Good M D R S) (size : n=100*D*M^4) {Z : Finset ℤ}
    (bound : ∀ x ∈ Z, x ∈ Margins.seg (1100*n)) (x : ℤ) (hx : x ∈ add Z (top D n)) :
    0 ≤ x ∧ x ≤ w n := by
  obtain ⟨a,ha,b,hb,rfl⟩ := DirectPair.mem_add.mp hx
  have hn := room H size
  have := Margins.mem_seg.mp (bound a ha)
  have bound' := (topSpan hn.2).2.2 b hb
  unfold v at bound'
  unfold w T
  omega

lemma xPart (x : ℤ) (hx : x ∈ add (red M n R) (top D n)) :
    ∃ y b P j f : ℤ, y ∈ High.label ∧ Rfull M (M^4) R b ∧
    Clean.Group D P j f ∧ x=60*(n:ℤ)*(y+P)+(n:ℤ)*j+b+f := by
  obtain ⟨a,ha,t,ht,rfl⟩ := DirectPair.mem_add.mp hx
  obtain ⟨y,hy,b,hb,rfl⟩ := (mem_filter.mp ha).2
  obtain ⟨P,j,f,hg,rfl⟩ := topSpec.mp ht
  exact ⟨y,b,P,j,f,hy,hb,hg,by ring⟩

lemma yPart (x : ℤ) (hx : x ∈ add (blue M n S) (top D n)) :
    ∃ s i C k t : ℤ, Sfull M (M^4) S s ∧ 0 ≤ i ∧ i < 5 ∧
    Clean.Group D C k t ∧ x=60*(n:ℤ)*C+(n:ℤ)*(12*i+k)+s+t := by
  obtain ⟨a,ha,z,hz,rfl⟩ := DirectPair.mem_add.mp hx
  obtain ⟨s,hs,i,l,u,rfl⟩ := (mem_filter.mp ha).2
  obtain ⟨C,k,t,hg,rfl⟩ := topSpec.mp hz
  exact ⟨s,i,C,k,t,hs,l,u,hg,by ring⟩

lemma dx (H : Good M D R S) (co : BudgetMask.Colours D R S) (size : n=100*D*M^4) :
    PlacementV4.Direct (red M n R) (top D n) := by
  intro a ha a' ha' x hx x' hx' e
  obtain ⟨y,hy,b,hb,rfl⟩ := (mem_filter.mp ha).2
  obtain ⟨y',hy',b',hb',rfl⟩ := (mem_filter.mp ha').2
  obtain ⟨P,j,f,hg,rfl⟩ := topSpec.mp hx
  obtain ⟨Q,k,f',hg',rfl⟩ := topSpec.mp hx'
  have u := rangeSum H size (Or.inl hb) (Clean.bottom hg)
  have u' := rangeSum H size (Or.inl hb') (Clean.bottom hg')
  obtain ⟨high,low⟩ := PlacementV4.lowUnique n (60*(y+P)+j) (60*(y'+Q)+k) (b+f) (b'+f')
    (room H size).1 (by omega) (by omega) (by linarith only [e])
  obtain ⟨hp,hf⟩ := kindOf hg
  obtain ⟨hq,hf'⟩ := kindOf hg'
  have hh := classify hp
  have hh' := classify hq
  have := High.label_bounds hy
  have := High.label_bounds hy'
  have pq := sep hh.1 hh'.1 (by omega) (by omega)
  have jk : j=k := by omega
  have yy : y=y' := by omega
  subst Q k y'
  have bb := (R_direct H co.2.2.1 (letterOpt _ _) hb hb' hf hf'
    (k:=0) (by simpa using low)).2.1
  rw [bb]

lemma dy (H : Good M D R S) (co : BudgetMask.Colours D R S) (size : n=100*D*M^4) :
    PlacementV4.Direct (blue M n S) (top D n) := by
  intro a ha a' ha' x hx x' hx' e
  obtain ⟨s,hs,i,l,u,rfl⟩ := (mem_filter.mp ha).2
  obtain ⟨s',hs',i',l',u',rfl⟩ := (mem_filter.mp ha').2
  obtain ⟨P,j,f,hg,rfl⟩ := topSpec.mp hx
  obtain ⟨Q,k,f',hg',rfl⟩ := topSpec.mp hx'
  have r := rangeSum H size (Or.inr hs) (Clean.bottom hg)
  have r' := rangeSum H size (Or.inr hs') (Clean.bottom hg')
  obtain ⟨high,low⟩ := PlacementV4.lowUnique n (60*P+12*i+j) (60*Q+12*i'+k) (s+f) (s'+f')
    (room H size).1 (by omega) (by omega) (by linarith only [e])
  obtain ⟨hp,hf⟩ := kindOf hg
  obtain ⟨hq,hf'⟩ := kindOf hg'
  have hh := classify hp
  have hh' := classify hq
  have pq : P=Q := by omega
  have jk : j=k := by omega
  have ii : i=i' := by omega
  subst Q k i'
  have ss := (S_direct H co.2.2.2.1 (letterOpt _ _) hs hs' hf hf'
    (k:=0) (by simpa using low)).2.1
  rw [ss]

lemma xPure (H : Good M D R S) (size : n=100*D*M^4)
    (x : ℤ) (hx : x ∈ add (red M n R) (top D n))
    (l : Clean.L n ≤ x) (u : x < Clean.L n+n) :
    DigitLink.left_group M (M^4) R (Clean.L n) x := by
  obtain ⟨y,b,P,j,f,hy,hb,hg,e⟩ := xPart x hx
  have h := rangeSum H size (Or.inl hb) (Clean.bottom hg)
  have hh := classify (kindOf hg).1
  have := High.label_bounds hy
  have high := (PlacementV4.lowUnique n (60*(y+P)+j) (60*(17+High.first 57))
    (b+f) (x-Clean.L n) (room H size).1 (by omega) (by omega)
    (by unfold Clean.L; linarith only [e])).1
  have c : core (High.first 57) := Or.inl ⟨57,by norm_num,by norm_num,by norm_num [High.first]⟩
  have pq := sep hh.1 c (by omega) (by omega)
  have ey : y=17 := by omega
  have ej : j=0 := by omega
  have hf := (kindOf hg).2
  rw [pq,ej] at hf
  have f' : f ∈ Filler.F D := by simpa [letter,High.first] using hf
  refine ⟨b,f,hb,f',?_⟩
  rw [e,pq,ej,ey]
  unfold Clean.L
  ring

lemma yPure (H : Good M D R S) (size : n=100*D*M^4)
    (x : ℤ) (hx : x ∈ add (blue M n S) (top D n))
    (l : Clean.B n ≤ x) (u : x < Clean.B n+60*n) :
    DigitLink.right_group M (M^4) S (Clean.B n) 12 x := by
  obtain ⟨s,i,P,j,f,hs,li,ui,hg,e⟩ := yPart x hx
  have h := rangeSum H size (Or.inr hs) (Clean.bottom hg)
  have hh := classify (kindOf hg).1
  have hn := room H size
  have lo := mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ 12*i+j by omega)
  have hi := mul_le_mul_of_nonneg_left (show 12*i+j ≤ 59 by omega) (Int.natCast_nonneg n)
  have high := (PlacementV4.lowUnique (60*n) P (High.second 2 1)
    ((n:ℤ)*(12*i+j)+s+f) (x-Clean.B n) (by omega) (by omega) (by omega)
    (by unfold Clean.B; linarith only [e])).1
  have hf := (kindOf hg).2
  rw [letter,if_neg (by rw [high]; unfold High.second; omega)] at hf
  refine ⟨s,f,i,j,hs,hf,li,ui,hh.2.1,hh.2.2,?_⟩
  rw [e,high,lengthEq size]
  unfold Clean.B
  ring

#print axioms dx
#print axioms dy
#print axioms xPure
#print axioms yPure
end Pack.Stamp

