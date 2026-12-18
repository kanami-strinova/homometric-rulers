import Tracks

/-! A covering by interval starts. Auxiliary interactions use two Cartesian
products. Within each main progression only the index difference matters,
so there are at most 2N exceptional intervals per progression. -/

open Finset DirectPair
noncomputable section
namespace Pack

variable {n d D M : ℕ} {R S : Finset (Filler.Coord D)} {V X Y A : Finset ℤ}
  {mask : Finset ℕ} {p : Plan n d}

private def betweenBad (n : ℕ) (I J : Finset ℤ) : Finset ℤ :=
  (I ×ˢ J).image fun ab => ab.2-ab.1-1000000000*(n:ℤ)

private def withinBad (p : Plan n d) (s : Bool) : Finset ℤ :=
  (range (2*p.N)).image fun i : ℕ =>
    step p s * ((i:ℤ)-p.N) - 1000000000*(n:ℤ)

private lemma posBound (p : Plan n d) (s : Bool) : (pos p s).card ≤ p.N := by
  unfold pos Margins.seg asInts
  exact card_image_le.trans (card_image_le.trans (by simp))

private lemma badBound {I J : Finset ℤ}
    (hi : I.card ≤ 2*p.N+1000000000*p.b) (hj : J.card ≤ 1000000000*p.b) :
    ((betweenBad n I J ∪ betweenBad n J I) ∪ (withinBad p false ∪ withinBad p true)).card
      ≤ 10^20*p.N*p.b := by
  have ab (X Y : Finset ℤ) : (betweenBad n X Y).card ≤ X.card*Y.card := by
    exact card_image_le.trans (by rw [card_product])
  have same (s : Bool) : (withinBad p s).card ≤ 2*p.N := by
    exact card_image_le.trans (by rw [card_range])
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (ab I J) (ab J I)))
    ((card_union_le _ _).trans (Nat.add_le_add (same false) (same true)))).trans ?_)
  have h1 := Nat.mul_le_mul hi hj
  have h2 := Nat.mul_le_mul hj hi
  have h3 := Nat.mul_le_mul_right p.b p.bsize
  have h4 := Nat.mul_le_mul_left p.N (show 1 ≤ p.b from p.bpos)
  linarith only [h1,h2,h3,h4,Nat.zero_le (p.N*p.b)]

private lemma betweenMem {I J : Finset ℤ} {x y : ℤ} (n : ℕ)
    (hx : x ∈ I) (hy : y ∈ J) :
    y-x-1000000000*(n:ℤ) ∈ betweenBad n I J :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

private lemma withinMem (s : Bool) {i j : ℤ}
    (il : 0 ≤ i) (iu : i < p.N) (jl : 0 ≤ j) (ju : j < p.N) :
    atPos p s j - atPos p s i - 1000000000*(n:ℤ) ∈ withinBad p s := by
  rw [dist]
  refine mem_image.mpr ⟨(j-i+p.N).toNat,mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show ((j-i+p.N).toNat:ℤ)-p.N = j-i by omega]

theorem cover_bad (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A) :
    ∃ idx bad : Finset ℤ, idx.card ≤ 2*p.N+1000000000*p.b ∧
    (∀ x ∈ add (allU p X Y A) V, ∃ a ∈ idx, a ≤ x ∧ x < a+1000000000*(n:ℤ)) ∧
    bad.card ≤ 10^20*p.N*p.b ∧
    ∀ h : ℕ, (∀ x ∈ bad, (h:ℤ) < x ∨ x+2000000000*(n:ℤ) ≤ h) →
      ∀ q ∈ Lower.bin (add (allU p X Y A) V) h, Hit p X Y V false q.1 ∧ Hit p X Y V true q.2 := by
  obtain ⟨aux,haux,caux⟩ := ap.cover
  let idx := (pos p false ∪ pos p true) ∪ aux
  let bad := (betweenBad n idx aux ∪ betweenBad n aux idx) ∪
    (withinBad p false ∪ withinBad p true)
  have hi : idx.card ≤ 2*p.N+1000000000*p.b := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (posBound p false) (posBound p true))) haux)
  have width : w n < 1000000000*(n:ℤ) := by unfold w T; have := p.hn; omega
  have hitCov {x : ℤ} {s : Bool} (hx : Hit p X Y V s x) :
      ∃ a ∈ idx, a ≤ x ∧ x < a+1000000000*(n:ℤ) := by
    obtain ⟨i,il,iu,hx⟩ := hx
    have hm : atPos p s i ∈ pos p s :=
      mem_image_of_mem _ (Margins.mem_seg.mpr ⟨il,iu⟩)
    obtain ⟨xl,xu⟩ := limits ti hx
    refine ⟨atPos p s i,mem_union.mpr (Or.inl (mem_union.mpr ?_)),xl,by omega⟩
    cases s
    · exact Or.inl hm
    · exact Or.inr hm
  have cov : ∀ x ∈ add (allU p X Y A) V, ∃ a ∈ idx, a ≤ x ∧ x < a+1000000000*(n:ℤ) := by
    intro x hx
    rcases classify hx with h|h|h
    · exact hitCov h
    · exact hitCov h
    obtain ⟨a,ha,lo,up⟩ := caux _ h
    exact ⟨a,mem_union.mpr (Or.inr ha),lo,up⟩
  refine ⟨idx,bad,hi,cov,badBound hi haux,?_⟩
  rintro h clean ⟨x,y⟩ hxy
  simp only [Lower.bin,Lower.pairs,mem_filter,mem_product,Lower.lag] at hxy
  obtain ⟨⟨⟨hx,hy⟩,le⟩,eq⟩ := hxy
  have miss {a b : ℤ} (xl : a ≤ x) (xu : x < a+1000000000*(n:ℤ))
      (yl : b ≤ y) (yu : y < b+1000000000*(n:ℤ))
      (hm : b-a-1000000000*(n:ℤ) ∈ bad) : False := by
    have := clean _ hm
    omega
  have main {s : Bool} (ax : Hit p X Y V s x) (ay : Hit p X Y V s y) : False := by
    obtain ⟨i,il,iu,ix⟩ := ax
    obtain ⟨j,jl,ju,jy⟩ := ay
    obtain ⟨xl,xu⟩ := limits ti ix
    obtain ⟨yl,yu⟩ := limits ti jy
    apply miss xl (by omega) yl (by omega)
    have hm := withinMem s il iu jl ju
    apply mem_union.mpr
    right
    cases s
    · exact mem_union.mpr (Or.inl hm)
    · exact mem_union.mpr (Or.inr hm)
  have mainHit {z : ℤ} (hz : z ∈ add (allU p X Y A) V) (ha : z ∉ add A V) :
      Hit p X Y V false z ∨ Hit p X Y V true z := by
    rcases classify hz with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (ha h).elim
  have nx : x ∉ add A V := by
    intro ha
    obtain ⟨a,hA,xl,xu⟩ := caux _ ha
    obtain ⟨b,hB,yl,yu⟩ := cov _ hy
    exact miss xl xu yl yu (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inr (betweenMem n hA hB)))))
  have ny : y ∉ add A V := by
    intro ha
    obtain ⟨a,hA,xl,xu⟩ := cov _ hx
    obtain ⟨b,hB,yl,yu⟩ := caux _ ha
    exact miss xl xu yl yu (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl (betweenMem n hA hB)))))
  rcases mainHit hx nx with ax|ax <;> rcases mainHit hy ny with ay|ay
  · exact (main ax ay).elim
  · exact ⟨ax,ay⟩
  · obtain ⟨i,il,_,ix⟩ := ax
    obtain ⟨j,_,ju,jy⟩ := ay
    have xl := (limits ti ix).1
    have yu := (limits ti jy).2
    have := cross_gap p ju il
    omega
  · exact (main ax ay).elim

#print axioms cover_bad

end Pack
