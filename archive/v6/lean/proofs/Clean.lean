import Middle

open Finset Digits Lower DirectPair

namespace Clean
variable {U V : Finset ℤ} {M D : ℕ} {R S : Finset (Filler.Coord D)}
variable {h : ℕ} {a : ℤ}

/-- Index in the increasing list 1,2,5,15,17. -/
def idx (x : ℤ) := if x=1 then 0 else if x=2 then 1 else if x=5 then 2
  else if x=15 then 3 else (4 : ℤ)

/-- Either group of V. P is the high label, j the twelve-way digit
and f the bottom digit. -/
def Group (D : ℕ) (P j f : ℤ) : Prop :=
  (∃ J : ℤ, 0 ≤ J ∧ J < 60 ∧ P = High.first J ∧ j=0 ∧ f ∈ Filler.F D) ∨
  (∃ x ∈ High.label, P = High.second x (idx x) ∧ 0 ≤ j ∧ j < 12 ∧ f ∈ Filler.G)

def L (N : ℤ) := 60*N*17+60*N*High.first 57
def B (N : ℤ) := 60*N*High.second 2 1

/-- Candidate ordered pair from arbitrary main blocks of types one and
two, allowing both orientations at either end. -/
def Candidate (g : Lift.Grid h) (M D : ℕ) (R S : Finset (Filler.Coord D))
    (q : Site) : Prop :=
  let N := n D (M^4)
  ∃ u v y b s i P j f C k t : ℤ,
    0 ≤ u ∧ u < g.N ∧ 0 ≤ v ∧ v < g.N ∧ y ∈ High.label ∧
    Rfull M (M^4) R b ∧ Sfull M (M^4) S s ∧ 0 ≤ i ∧ i < 5 ∧
    Group D P j f ∧ Group D C k t ∧
    q.1=g.left u+60*N*(y+P)+N*j+b+f ∧
    q.2=g.right v+60*N*C+N*(12*i+k)+s+t

/-- What remains of the geometry after removing same-type and auxiliary
differences. Full membership of the two template groups and absence of
extraneous marks in their windows are prescribed at every grid position.
Only coarse candidate membership is required of the actual products. -/
def Raw (U V : Finset ℤ) (M D : ℕ) (R S : Finset (Filler.Coord D)) (h : ℕ) (a : ℤ) : Prop :=
  let N := n D (M^4)
  ∃ g : Lift.Grid h, g.T=75600*N ∧ 60*N*483858 ≤ g.w ∧
    (∃ l : ℤ, (h:ℤ)=75600*N*l+60*N*48+a) ∧
    Lift.Groups U V M D (M^4) R S g (60*N*17) (60*N*High.first 57) (B N) 12 ∧
    (∀ i : ℤ, 0 ≤ i → i < g.N → ∀ y ∈ add U V, g.left i+L N ≤ y →
      y < g.left i+L N+N → DigitLink.left_group M (M^4) R (g.left i+L N) y) ∧
    (∀ j : ℤ, 0 ≤ j → j < g.N → ∀ y ∈ add U V, g.right j+B N ≤ y →
      y < g.right j+B N+60*N → DigitLink.right_group M (M^4) S (g.right j+B N) 12 y) ∧
    ∀ q ∈ bin (add U V) h, Candidate g M D R S q

lemma bottom {P j f : ℤ} (hg : Group D P j f) :
    f ∈ Filler.F D ∨ f ∈ Filler.G := by
  rcases hg with ⟨_,_,_,_,_,hf⟩|⟨_,_,_,_,_,hf⟩
  · exact Or.inl hf
  exact Or.inr hf

theorem identify (H : Digits.Good M D R S) (ha : 2*n D (M^4) ≤ a)
    (ha' : a < 3*n D (M^4)) (div : p D ∣ a)
    {y b s i P j f C k t : ℤ} (hy : y ∈ High.label)
    (hb : Rfull M (M^4) R b) (hs : Sfull M (M^4) S s) (il : 0 ≤ i) (iu : i < 5)
    (hP : Group D P j f) (hC : Group D C k t)
    (m : High.Matches (n D (M^4)) a
      (s+t-b-f+n D (M^4)*(12*i+k-j)) (C-y-P)) :
    y=17 ∧ P=High.first 57 ∧ C=High.second 2 1 ∧ j=0 ∧ i=0 ∧ k=2 ∧
    s+t-b-f+n D (M^4)*(12*i+k-j)=a ∧ 0 ≤ b+f ∧ b+f < n D (M^4) := by
  have hn := full_height H
  obtain ⟨dl,du⟩ := High.difference_range H hb hs (bottom hP) (bottom hC)
  have lim := High.offset_range H (Or.inl hb) (bottom hP)
  rcases hP with ⟨J,jl,ju,rfl,rfl,hf⟩ | ⟨w,hw,rfl,jl,ju,hf⟩ <;>
    rcases hC with ⟨J',kl,ku,rfl,rfl,hg⟩ | ⟨x,hx,rfl,kl,ku,hg⟩
  · simp only [add_zero,sub_zero] at m
    exact (High.exclude11 hn ha ha' dl du i J J' y m).elim
  · simp only [sub_zero] at m
    obtain ⟨rfl,rfl,rfl,rfl,rfl,u,_,bb,ff,gg,ss⟩ :=
      High.recover12 H ha ha' div hb hs hf hg il iu kl ku hx hy jl ju m
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by linarith,lim⟩
  · simp only [add_zero] at m
    exact (High.exclude21 hn ha ha' dl du il iu jl ju hy hw J' (idx w) m).elim
  exact (High.exclude22 hn ha ha' dl du il iu jl ju kl ku hy hw hx (idx w) (idx x) m).elim

#print axioms identify

theorem recover (H : Digits.Good M D R S) (ha : 2*n D (M^4) ≤ a)
    (ha' : a < 3*n D (M^4)) (div : p D ∣ a)
    {g : Lift.Grid h} (period : g.T=75600*n D (M^4))
    {l : ℤ} (target : (h:ℤ)=75600*n D (M^4)*l+60*n D (M^4)*48+a)
    {q : Site} (hq : q ∈ bin (add U V) h) (hc : Candidate g M D R S q) :
    ∃ u v b : ℤ, 0 ≤ u ∧ u < g.N ∧ 0 ≤ b ∧ b < n D (M^4) ∧
      q.1=g.left u+L (n D (M^4))+b ∧ q.2=g.right v+B (n D (M^4))+a+b ∧
      (h:ℤ)=g.right v+(B (n D (M^4))+a)-(g.left u+L (n D (M^4))) := by
  obtain ⟨u,v,y,b,s,i,P,j,f,C,k,t,ul,uu,_,_,hy,hb,hs,il,iu,hP,hC,e₁,e₂⟩ := hc
  have d : (h:ℤ)=q.2-q.1 := by
    simp only [bin,pairs,mem_filter,lag] at hq
    omega
  have m : High.Matches (n D (M^4)) a
      (s+t-b-f+n D (M^4)*(12*i+k-j)) (C-y-P) := by
    refine ⟨l-(g.C*g.N+g.N*v-g.t*u),?_⟩
    unfold Lift.Grid.left at e₁
    unfold Lift.Grid.right at e₂
    rw [period] at e₁ e₂
    linarith only [target,d,e₁,e₂]
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,low,lo,up⟩ := identify H ha ha' div hy hb hs il iu hP hC m
  refine ⟨u,v,b+f,ul,uu,lo,up,?_,?_,?_⟩
  · unfold L
    linarith only [e₁]
  · unfold B
    linarith only [e₂,low]
  unfold B L
  linarith only [e₁,e₂,low,d]

theorem select (H : Digits.Good M D R S) (ha : 2*n D (M^4) ≤ a)
    (ha' : a < 3*n D (M^4)) (div : p D ∣ a)
    (raw : Raw U V M D R S h a) :
    ∃ L B : ℤ, DigitLink.Windows (DirectPair.add U V) M (M^4) R S L B 12 h ∧
    (h:ℤ)=B+a-L := by
  obtain ⟨g,period,width,⟨l,target⟩,groups,left,right,all⟩ := raw
  let N := n D (M^4)
  have hn : 0 < N := full_height H
  have al : 2*N ≤ a := ha
  have ar : a < 3*N := ha'
  have bd : -g.w ≤ B N+a-L N ∧ B N+a-L N ≤ g.w := by
    change 60*N*483858 ≤ g.w at width
    unfold B L High.first High.second
    constructor <;> linarith
  have cong : g.T ∣ (h:ℤ)-(B N+a-L N) := by
    rw [period]
    refine ⟨l-(6*(60+1)-6*57-1),?_⟩
    unfold B L N High.first High.second
    linarith only [target]
  obtain ⟨i,j,il,iu,jl,ju,eq,uniq⟩ := Lift.lift_iff g (L N) (B N+a) bd.1 bd.2 cong
  refine ⟨g.left i+L N,g.right j+B N,?_,by omega⟩
  constructor
  · intro q hq
    obtain ⟨u,v,b,ul,uu,bl,bu,e₁,e₂,e⟩ := recover H ha ha' div period target hq (all q hq)
    obtain ⟨rfl,rfl⟩ := uniq u v ul uu e
    change b < N at bu
    change q.1=g.left u+L N+b at e₁
    change q.2=g.right v+B N+a+b at e₂
    change _ ∧ _ < g.left u+L N+N ∧ _ ∧ _ < g.right v+B N+5*12*N
    omega
  · exact left i il iu
  · simpa only [show (5:ℤ)*12=60 by norm_num] using right j jl ju
  · rintro y ⟨b,f,hb,hf,rfl⟩
    convert put (groups.red i il iu b hb) (groups.left f hf) using 1
    unfold L N
    ring
  · rintro y ⟨s,t,I,J,hs,ht,Il,Iu,Jl,Ju,rfl⟩
    convert put (groups.blue j jl ju s hs I Il Iu) (groups.right J Jl Ju t ht) using 1
    unfold N
    ring

#print axioms recover
#print axioms select
end Clean
