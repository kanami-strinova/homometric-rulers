import Tracks
open Finset DirectPair Digits Lower
noncomputable section
namespace Pack
variable {n d D M : ℕ} {R S : Finset (Filler.Coord D)} {V X Y A : Finset ℤ}
  {mask : Finset ℕ} {p : Plan n d}

lemma copies {s : Bool} (dx : PlacementV4.Direct X V)
    (bx : ∀ x ∈ add X V, 0 ≤ x ∧ x ≤ w n) : PlacementV4.Direct (add (pos p s) X) V := by
  apply direct_copies dx bx
  intro x hx y hy xy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have a : 0 ≤ w n := by unfold w T; positivity
  rcases lt_trichotomy i j with lt|eq|gt
  · have := gap p s lt; omega
  · subst i; omega
  · have := gap p s gt; omega

lemma direct (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A) :
    PlacementV4.Direct (allU p X Y A) V := by
  have single (s : Bool) : Separate (add (pos p s) (part X Y s)) A V := by
    intro z hz
    obtain ⟨i,il,iu,h⟩ := copy_mem hz
    obtain ⟨l,u⟩ := limits ti h
    exact not_aux ap il iu l u
  refine direct_union (direct_union (copies ti.dx ti.bx) (copies ti.dy ti.by') ?_)
    ap.direct (separate_union (single false) (single true))
  intro z hz hy
  obtain ⟨i,_,iu,hx⟩ := copy_mem hz
  obtain ⟨j,jl,_,hy⟩ := copy_mem hy
  have a := ti.bx _ hx
  have b := ti.by' _ hy
  have c := cross_gap p iu jl
  omega

lemma span (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A) :
    Span (allU p X Y A) (E n d) := by
  refine ⟨mem_union_right _ ap.spanA.1,mem_union_right _ ap.spanA.2.1,?_⟩
  intro x hx
  have main (s : Bool) (h : Hit p X Y V s x) : 0 ≤ x ∧ x ≤ E n d := by
    obtain ⟨i,il,iu,hi⟩ := h
    obtain ⟨l,u⟩ := limits ti hi
    have := (far p il iu l u).1
    omega
  rcases mem_union.mp hx with h|h
  · rcases union_mem (put h ti.spanV.1) with b|b
    · apply main false; rw [add_zero] at b; exact copy_mem b
    · apply main true; rw [add_zero] at b; exact copy_mem b
  exact ap.spanA.2.2 x h

lemma inside : add A V ⊆ add (allU p X Y A) V := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact put (mem_union_right _ hx) hy

def grid (p : Plan n d) (h : ℕ) (hl : h0 n p.N ≤ h) (hu : (h:ℤ) ≤ h1 n p.N) :
    Lift.Grid h :=
  ⟨2000,4000,p.N,p.q,T n,p.Y,w n,by decide,by have := p.large; omega,p.residue,
    tp p,hl,hu⟩

lemma groups (ti : Tile M D n R S V X Y) (size : Digits.n D (M^4)=(n:ℤ))
    {h : ℕ} (hl : h0 n p.N ≤ h) (hu : (h:ℤ) ≤ h1 n p.N)
    {x y J : ℤ} (hx : x ∈ High.label) (hy : y ∈ High.label) (jl : 0 ≤ J) (ju : J < 60) :
    Lift.Groups (allU p X Y A) V M D (M^4) R S (grid p h hl hu)
      (60*(n:ℤ)*y) (60*(n:ℤ)*High.first J) (60*(n:ℤ)*High.second x (Clean.idx x)) 12 := by
  refine ⟨?_,?_,ti.left J jl ju,?_⟩
  · intro a al au b hb
    have l : atPos p false a ∈ pos p false :=
      mem_image_of_mem _ (Margins.mem_seg.mpr ⟨al,au⟩)
    rw [add_assoc]
    exact mem_union_left _ (mem_union_left _ (put l (ti.red y hy b hb)))
  · intro b bl bu s hs i il iu
    have l : atPos p true b ∈ pos p true :=
      mem_image_of_mem _ (Margins.mem_seg.mpr ⟨bl,bu⟩)
    rw [size]
    exact mem_union_left _ (mem_union_right _ (put l (ti.blue s hs i il iu)))
  · intro j j0 j1 f hf
    rw [size]
    exact ti.right x hx j j0 j1 f hf

lemma main (ti : Tile M D n R S V X Y) (size : Digits.n D (M^4)=(n:ℤ))
    {h : ℕ} (hl : h0 n p.N ≤ h) (hu : (h:ℤ) ≤ h1 n p.N) :
    Nonempty (Main (allU p X Y A) V M D R S h) := by
  refine ⟨⟨grid p h hl hu,?_,?_,?_⟩⟩
  · rw [size]; rfl
  · rw [size]; change _ ≤ w n; unfold w T; omega
  · intro x hx y hy J jl ju
    refine ⟨Clean.idx x,?_,?_,?_⟩
    · unfold Clean.idx; split_ifs <;> decide
    · unfold Clean.idx; split_ifs <;> decide
    rw [size]
    exact groups ti size hl hu hx hy jl ju

lemma pure_left (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A)
    {i x : ℤ} (il : 0 ≤ i) (iu : i < p.N) (h : x ∈ add (allU p X Y A) V)
    (xl : atPos p false i+Clean.L n ≤ x) (xu : x < atPos p false i+Clean.L n+n) :
    DigitLink.left_group M (M^4) R (atPos p false i+Clean.L n) x := by
  have a : 0 ≤ Clean.L n ∧ Clean.L n+n ≤ w n := by unfold Clean.L High.first w T; omega
  have b := pin ti ap il iu (s:=false) (by omega) (by omega) h
  obtain ⟨r,f,hr,hf,eq⟩ := ti.pureX _ b (by omega) (by omega)
  exact ⟨r,f,hr,hf,by omega⟩

lemma pure_right (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A)
    {i x : ℤ} (il : 0 ≤ i) (iu : i < p.N) (h : x ∈ add (allU p X Y A) V)
    (xl : atPos p true i+Clean.B n ≤ x) (xu : x < atPos p true i+Clean.B n+60*n) :
    DigitLink.right_group M (M^4) S (atPos p true i+Clean.B n) 12 x := by
  have a : 0 ≤ Clean.B n ∧ Clean.B n+60*n ≤ w n := by unfold Clean.B High.second w T; omega
  have b := pin ti ap il iu (s:=true) (by omega) (by omega) h
  obtain ⟨r,f,i',j,hr,hf,u,t,c,e,eq⟩ := ti.pureY _ b (by omega) (by omega)
  exact ⟨r,f,i',j,hr,hf,u,t,c,e,by omega⟩

#print axioms direct
#print axioms span
#print axioms main
#print axioms pure_right
end Pack
