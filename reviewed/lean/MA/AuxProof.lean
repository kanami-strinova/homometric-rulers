import Blueprint

/-! Endpoints, injectivity, block cover and genuine fibers at both margins. -/

open Finset PlacementV4 DirectPair Margins
noncomputable section
namespace Pack
namespace Caps

variable {D n d : ℕ} {J : Finset ℤ} {F : ℤ → Finset ℤ} {W : Finset ℕ}

private theorem groups_bounded {a v : ℤ} (ha : 0 < a) (hv : Span J v) :
    ∃ B : Finset ℤ, (∀ x ∈ B, 0 ≤ x ∧ x ≤ v) ∧ Direct (shortGroups a v B) J ∧
      ∀ q : ℤ, 0 ≤ q → q ≤ (2*v+1)*a^2+v →
        ∃ i ∈ shortGroups a v B, ∃ j ∈ J, ∃ k ∈ shortGroups a v B,
          ∃ l ∈ J, k+l-(i+j)=q := by
  have vp := (hv.2.2 v hv.2.1).1
  let D := asInts (range (v.toNat+1))
  have mem (x : ℤ) : x ∈ D ↔ 0 ≤ x ∧ x ≤ v := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hy
      omega
    · intro h
      exact mem_image.mpr ⟨x.toNat,mem_range.mpr (by omega),by omega⟩
  obtain ⟨B,sub,b0,dir,cov⟩ := shortBase D J ((mem 0).mpr (by omega)) hv.1
  refine ⟨B,(fun b hb => (mem b).mp (sub hb)),short_coarse vp (fun b hb => (mem b).mp (sub hb)) hv.2.2 dir,?_⟩
  intro q q0 qu
  obtain ⟨i,j,r,i0,iu,j0,ju,rl,ru,eq⟩ := shortDigits q a v ha vp q0 qu
  have ri : (2*v+1)*i ∈ scaled (2*v+1) (shortIndices a) :=
    mem_image_of_mem _ (small_index i0 iu)
  have rj : (2*v+1)*(a*j) ∈ scaled (2*v+1) (shortIndices a) :=
    mem_image_of_mem _ (large_index j0 ju)
  by_cases pos : 0 ≤ r
  · obtain ⟨b,hb,x,hx,y,hy,e⟩ := cov r ((mem r).mpr ⟨pos,ru⟩)
    exact ⟨_,put ri b0,y,hy,_,put rj hb,x,hx,by linarith⟩
  · obtain ⟨b,hb,x,hx,y,hy,e⟩ := cov (-r) ((mem (-r)).mpr (by omega))
    exact ⟨_,put ri hb,x,hx,_,put rj b0,y,hy,by linarith⟩

private theorem short_edge {d : ℕ} (a v C τ N w Y : ℤ)
    (hd : 7 ≤ D) (hn : 100*D ≤ n)
    (ha : 0 < a) (hv : Span J v)
    (mask : BudgetMask.Auxiliary D n W)
    (letters : ∀ j ∈ J, F j = Filler.F D ∨ F j = Filler.G)
    (hT : (n:ℤ) ≤ n*τ*N) (hw : w ≤ (n:ℤ)*τ*N)
    (hceil : (C+2)*τ*N ≤ (2*v+1)*a^2) :
    ∃ B : Finset ℤ,
      (∀ x ∈ B, 0 ≤ x ∧ x ≤ v) ∧
      let U := (shortSet n a v B W).image (fun x => Y+x)
      let V := digits n J F
      Direct U V ∧ ∀ A : Finset ℤ, add U V ⊆ A →
      ∀ h : ℕ, (h:ℤ)<C*n*τ*N+w → Lower.Edge A W d D n h := by
  obtain ⟨B,subB,bd,cov⟩ := groups_bounded ha hv
  let U := (shortSet n a v B W).image (fun x => Y+x)
  let V := digits n J F
  have low := mask_low mask (by omega) (by omega) letters
  refine ⟨B,subB,direct_translate Y (low.lift bd),?_⟩
  intro A sub h hh
  have fiber (i : ℤ) (hi : i ∈ shortGroups a v B) (j : ℤ) (hj : j ∈ J) :
      block A W (Y+(n:ℤ)*(i+j)) (F j) := by
    intro f hf x hx
    have xU : Y+((n:ℤ)*i+x) ∈ U :=
      mem_image_of_mem _ (mem_digits.mpr ⟨i,hi,x,mem_image_of_mem _ hx,rfl⟩)
    have yV : (n:ℤ)*j+f ∈ V := mem_digits.mpr ⟨j,hj,f,hf,rfl⟩
    rw [show Y+(n:ℤ)*(i+j)+f+x=Y+((n:ℤ)*i+x)+((n:ℤ)*j+f) by ring]
    exact sub (put xU yV)
  obtain ⟨q,ql,qu,lo,up⟩ := nearestShort h C n τ N w (2*v+1) a v
    (by omega) hT hw (hv.2.2 v hv.2.1).1 (by omega) hh hceil
  obtain ⟨i,hi,j,hj,k,hk,l,hl,eq⟩ := cov q ql qu
  rw [← eq] at lo up
  exact Or.inl ⟨_,_,_,_, letters j hj, letters l hl,
    fiber i hi j hj, fiber k hk l hl, by linarith, by linarith⟩

private theorem long_edge_blocks {A : Finset ℤ} {h : ℕ} {E v z H B b ℓ T g : ℤ}
    (hn : 0 < n)
    (he : E+v = (d:ℤ)-1) (hz : 0 < z) (hH : 0 < H)
    (hb : 0 < b) (hB : 0 < B) (ht : T = (n:ℤ)*(z*H)) (hg : g = B*T*b)
    (hr : (d:ℤ)-1-h < ℓ*g)
    (left : ∀ u s : ℤ, 0 ≤ u → u < H → 0 ≤ s → s < b →
      ∀ f ∈ Filler.F D, ∀ i ∈ W, (n:ℤ)*z*u+i+B*T*s+f ∈ A)
    (right : ∀ j r k : ℤ, 0 ≤ j → j < z → 0 ≤ r → r < B → 0 ≤ k → k < ℓ →
      ∀ γ ∈ Filler.G, ∀ i ∈ W, E-i-T*r-g*k+(v-((n:ℤ)*j+3-γ)) ∈ A) :
    Lower.Edge A W d D n h := by
  right
  intro q lo hi
  obtain ⟨j,u,r,s,k,hj,hj',hu,hu',hr₀,hr',hs,hs',hk,hk',pair⟩ :=
    PlacementV4.terminalPairs E v n z H B b ℓ T g q (by omega) hz hH hB hb ht hg lo (hi.trans_lt hr)
  refine ⟨(n:ℤ)*z*u+B*T*s, E-T*r-g*k+(v-(n:ℤ)*j),?_,?_,?_⟩
  · have e := (pair 0 3 3 0 0).1
    simp only [PlacementV4.caps] at e
    linarith
  · intro i hi'
    convert left u s hu hu' hs hs' 0 (by simp [Filler.F]) i hi' using 1
    ring
  · intro γ hγ i hi'
    convert right j r k hj hj' hr₀ hr' hk hk' γ hγ i hi' using 1
    ring


private theorem long_edge {E v z H B b ℓ T g : ℤ}
    (hd : 7 ≤ D) (hn : 100*D ≤ n)
    (mask : BudgetMask.Auxiliary D n W)
    (letters : ∀ j ∈ J, F j = Filler.F D ∨ F j = Filler.G)
    (hv : Span (digits n J F) v)
    (labels : ∀ ν ∈ J, ∀ μ ∈ J, ν%(z*H) = μ%(z*H) → ν = μ)
    (close : ∀ ν ∈ J, ∀ μ ∈ J, -(z*H) < ν-μ → ν-μ < z*H → -z < ν-μ ∧ ν-μ < z)
    (first : Filler.F D ⊆ digits n J F)
    (last : ∀ j : ℤ, 0 ≤ j → j < z →
      ∀ γ ∈ Filler.G, v-((n:ℤ)*j+3-γ) ∈ digits n J F)
    (he : E+v = (d:ℤ)-1) (hz : 0 < z) (hH : 0 < H)
    (hb : 0 < b) (hB : 0 < B) (ht : T = (n:ℤ)*(z*H)) (hg : g = B*T*b)
    (hs : v+T ≤ B*T) :
    let L := leftSet n z H B T b W
    let R := rightSet n E (z*H) B b ℓ W
    let V := digits n J F
    Direct L V ∧ Direct R V ∧
      ∀ A : Finset ℤ, add L V ⊆ A → add R V ⊆ A →
      ∀ h : ℕ, h < d → (d:ℤ)-1-h < ℓ*g → Lower.Edge A W d D n h := by
  have low := mask_low mask (by omega) (by omega) letters
  have htau := mul_pos hz hH
  have indices : ∀ i ∈ seg H, 0 ≤ z*i ∧ z*i < z*H := by
    intro i hi
    have := mem_seg.mp hi
    exact ⟨mul_nonneg hz.le this.1,mul_lt_mul_of_pos_left this.2 hz⟩
  refine ⟨low.left (z*H) z (B*T) v (seg H) (seg b) hz indices close hv (by rw [← ht]; exact hs) htau,
    low.right E (z*H) B b (seg B) (seg ℓ) htau hB hb (fun _ hi => mem_seg.mp hi) labels,?_⟩
  intro A ls rs h hh hr
  refine long_edge_blocks (by omega) he hz hH hb hB ht hg hr ?_ ?_
  · intro u s hu hu' hs₀ hs' f hf i hi
    have x : B*T*s ∈ scaled (B*T) (seg b) :=
      mem_image_of_mem _ (mem_seg.mpr ⟨hs₀,hs'⟩)
    have y : z*u ∈ scaled z (seg H) := mem_image_of_mem _ (mem_seg.mpr ⟨hu,hu'⟩)
    have z₁ : (n:ℤ)*(z*u)+i ∈ digits n (scaled z (seg H)) (fun _ => asInts W) :=
      mem_digits.mpr ⟨_,y,i,mem_image_of_mem _ hi,rfl⟩
    have k := ls (put (put x z₁) (first hf))
    convert k using 1
    ring
  · intro j r k hj hj' hr₀ hr' hk hk' γ hγ i hi
    have y : -((z*H)*r)-(B*(z*H)*b)*k ∈ rightIndex (z*H) B b (seg B) (seg ℓ) :=
      mem_image.mpr ⟨(r,k),mem_product.mpr ⟨mem_seg.mpr ⟨hr₀,hr'⟩,mem_seg.mpr ⟨hk,hk'⟩⟩,rfl⟩
    have j₁ : E+((n:ℤ)*(-((z*H)*r)-(B*(z*H)*b)*k)+(0-i)) ∈
        rightSet n E (z*H) B b ℓ W := mem_image_of_mem _
      (mem_digits.mpr ⟨_,y,_,flip 0 (mem_image_of_mem _ hi),rfl⟩)
    have j₂ := rs (put j₁ (last j hj hj' γ hγ))
    convert j₂ using 1
    rw [hg,ht]
    ring


/-- The left and right cap use different block steps. In the middle
auxiliary region a single cover center suffices for every coarse label
at a given short index. -/
private def leftCap (p : Plan n d) (W : Finset ℕ) :=
  leftSet n 12 6300 500 (T n) p.b W

private def rightCap (p : Plan n d) (W : Finset ℕ) :=
  rightSet n (E n d) (12*6300) 500 p.b p.ℓ W

private def inner (p : Plan n d) (B : Finset ℤ) (W : Finset ℕ) :=
  (shortSet n p.a 29031431 B W).image fun x => 2*g n p.b + x

private def oL (n : ℕ) (i : ℤ) := 500*T n*i

private def oR (p : Plan n d) (k : ℤ) := E n d-500*T n+1-g n p.b*k

private def oI (p : Plan n d) (q : ℤ) := 2*g n p.b+(n:ℤ)*(58062863*q)

private lemma stat_left (p : Plan n d) (mask : BudgetMask.Auxiliary D n W)
    {x : ℤ} (hx : x ∈ leftCap p W) :
    (0 ≤ x ∧ x < g n p.b) ∧
    ∃ i ∈ seg (p.b:ℤ), oL n i ≤ x ∧ x < oL n i+T n := by
  unfold leftCap leftSet at hx
  generalize he : (6300:ℤ) = H at hx
  obtain ⟨a,ha,y,hy,rfl⟩ := mem_add.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨z,hz,c,hc,rfl⟩ := mem_digits.mp hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  have mc := mask.2.1 _ hj
  have hn := p.hn
  have hp : 0 < (n:ℤ) := by omega
  have ui := mem_seg.mp hu
  have il := mem_seg.mp hi
  have ul := mul_nonneg hp.le (show 0 ≤ 12*u by omega)
  have uu := mul_le_mul_of_nonneg_left (show 12*u ≤ 75599 by omega) hp.le
  have nl : 0 < T n := by unfold T; omega
  have small : (n:ℤ)*(12*u)+(j:ℤ) < T n := by unfold T; omega
  have big := mul_nonneg (show 0 ≤ 500*T n by omega) il.1
  have hi' := mul_le_mul_of_nonneg_left (show i+1 ≤ (p.b:ℤ) by omega)
    (show 0 ≤ 500*T n by omega)
  refine ⟨⟨by omega, ?_⟩,i,hi,?_⟩
  · unfold g
    linarith
  · unfold oL
    omega

attribute [local irreducible] seg

private lemma stat_right (p : Plan n d) (mask : BudgetMask.Auxiliary D n W)
    {x : ℤ} (hx : x ∈ rightCap p W) :
    (E n d-p.ℓ*g n p.b ≤ x ∧ x ≤ E n d) ∧
    ∃ k ∈ seg p.ℓ, oR p k ≤ x ∧ x ≤ E n d-g n p.b*k := by
  unfold rightCap rightSet at hx
  generalize he : (500:ℤ) = B at hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,c,hc,rfl⟩ := mem_digits.mp hy
  obtain ⟨⟨r,k⟩,hrk,rfl⟩ := mem_image.mp hi
  obtain ⟨hr,hk⟩ := mem_product.mp hrk
  change r ∈ seg B at hr
  change k ∈ seg p.ℓ at hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  have mc := mask.2.1 _ hu
  have hn := p.hn
  have hb := p.bpos
  have ht : 0 < T n := by unfold T;omega
  have step : 500*T n ≤ g n p.b := by
    unfold g
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ p.b by omega)
      (show 0 ≤ 500*T n by omega)
  have ri := mem_seg.mp hr
  have ki := mem_seg.mp hk
  have lo := mul_nonneg ht.le ri.1
  have up := mul_le_mul_of_nonneg_left (show r ≤ 499 by omega) ht.le
  have kl := mul_nonneg (show 0 ≤ g n p.b by omega) ki.1
  have ku := mul_le_mul_of_nonneg_left (show k+1 ≤ p.ℓ by omega)
    (show 0 ≤ g n p.b by omega)
  have uc : (u:ℤ) < T n := by unfold T;omega
  clear hx
  simp only [← he]
  rw [show (n:ℤ) * (-(12*6300*r) - 500*(12*6300)*(p.b:ℤ)*k) =
    -(T n*r)-g n p.b*k by unfold g T;ring]
  refine ⟨⟨?_,by omega⟩,k,hk,?_,by omega⟩
  · linarith
  · unfold oR
    omega

private lemma index_bounds {q a : ℤ} (ha : 0 < a) (hq : q ∈ shortIndices a) :
    0 ≤ q ∧ q ≤ a^2 := by
  rcases mem_union.mp hq with l | r
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp l
    have := mem_range.mp hu
    exact ⟨by omega, le_trans (by omega : (u:ℤ) ≤ a) (by nlinarith)⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp r
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hu
    rw [pow_two]
    exact ⟨by positivity,mul_le_mul_of_nonneg_left (by omega) ha.le⟩

set_option maxHeartbeats 400000 in
private lemma stat_inner (p : Plan n d) (mask : BudgetMask.Auxiliary D n W)
    {B : Finset ℤ} (sb : ∀ z ∈ B, 0 ≤ z ∧ z ≤ 29031431)
    {x : ℤ} (hx : x ∈ inner p B W) :
    (2*g n p.b ≤ x ∧ x < 2*g n p.b + U0 n p.a) ∧
    ∃ q ∈ shortIndices p.a, oI p q ≤ x ∧ x < oI p q+29031432*(n:ℤ) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,c,hc,rfl⟩ := mem_digits.mp hy
  obtain ⟨j,hj,z,hz,rfl⟩ := mem_add.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  have mc := mask.2.1 _ hu
  have hn := p.hn
  have nz : 0 < (n:ℤ) := by omega
  have hi := sb z hz
  have zl := mul_nonneg nz.le hi.1
  have zu := mul_le_mul_of_nonneg_left hi.2 nz.le
  have aq := index_bounds p.apos hq
  have ql := mul_nonneg nz.le aq.1
  have qu := mul_le_mul_of_nonneg_left aq.2 nz.le
  unfold oI U0
  refine ⟨⟨?_,?_⟩,q,hq,?_,?_⟩ <;> linarith

private lemma ends (p : Plan n d) (mask : BudgetMask.Auxiliary D n W) :
    0 ∈ leftCap p W ∧ E n d ∈ rightCap p W := by
  have hb := p.bpos
  have hl := p.lpos
  have zero : (0:ℤ) ∈ asInts W := by
    exact mem_image.mpr ⟨0,mask.1,by simp⟩
  have sb : (0:ℤ) ∈ seg (p.b:ℤ) := mem_seg.mpr (by omega)
  have sk : (0:ℤ) ∈ seg p.ℓ := mem_seg.mpr (by omega)
  unfold leftCap rightCap leftSet rightSet
  generalize hh : (6300:ℤ) = H
  generalize he : (500:ℤ) = C
  constructor
  · exact mem_add.mpr ⟨_,mem_image_of_mem _ sb,_,mem_digits.mpr
      ⟨_,mem_image_of_mem _ (show (0:ℤ) ∈ seg H from mem_seg.mpr (by omega)),
        0,zero,rfl⟩,by simp⟩
  · exact mem_image.mpr ⟨_,mem_digits.mpr ⟨_,mem_image.mpr ⟨(0,0),
      mem_product.mpr ⟨mem_seg.mpr (by omega),sk⟩,rfl⟩,
      _,flip 0 zero,rfl⟩,by simp⟩

private lemma segSize (l : ℤ) : (seg l).card ≤ l.toNat := by
  unfold seg asInts
  exact card_image_le.trans (le_of_eq (card_range _))

private lemma shortSize (a : ℤ) : (shortIndices a).card ≤ 2*a.toNat+1 := by
  have f (r : ℕ) : (asInts (range r)).card ≤ r :=
    card_image_le.trans (le_of_eq (card_range _))
  unfold shortIndices scaled
  apply le_trans (card_union_le _ _)
  have u := Nat.add_le_add (f a.toNat)
    (le_trans (card_image_le (f := fun x : ℤ => a*x)) (f (a.toNat+1)))
  omega

private def index (p : Plan n d) : Finset ℤ :=
  (seg p.b).image (oL n) ∪ (shortIndices p.a).image (oI p) ∪ (seg p.ℓ).image (oR p)

private lemma count_index (p : Plan n d) : (index p).card ≤ 1000000000*p.b := by
  unfold index
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (segSize _)))
  apply le_trans (Nat.add_le_add (Nat.add_le_add (card_image_le.trans (segSize _))
    (card_image_le.trans (shortSize _))) (le_refl _))
  have := p.asize
  have := p.lsize
  have := p.bpos
  omega

private lemma decomp {L I R V : Finset ℤ} {x : ℤ} (hx : x ∈ add (L ∪ I ∪ R) V) :
    ∃ y z, (y ∈ L ∨ y ∈ I ∨ y ∈ R) ∧ z ∈ V ∧ x=y+z := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
  exact ⟨y,z,by simpa only [mem_union,or_assoc] using hy,hz,rfl⟩

private lemma lift_sub {L A V Z : Finset ℤ} (hl : L ⊆ A) (h : add A V ⊆ Z) :
    add L V ⊆ Z := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
  exact h (put (hl hy) hz)

/- The side conditions locate the three auxiliary sets before the
first main block or in one of the narrow terminal strips. -/
set_option maxHeartbeats 800000 in
private theorem combine {V B : Finset ℤ} (p : Plan n d)
    (mask : BudgetMask.Auxiliary D n W) (hv : Span V (v n))
    (sb : ∀ z ∈ B, 0 ≤ z ∧ z ≤ 29031431)
    (dl : Direct (leftCap p W) V) (di : Direct (inner p B W) V)
    (dr : Direct (rightCap p W) V)
    (small : ∀ Z : Finset ℤ, add (inner p B W) V ⊆ Z →
      ∀ h : ℕ, (h:ℤ) < h0 n p.N → Lower.Edge Z W d D n h)
    (large : ∀ Z : Finset ℤ, add (leftCap p W) V ⊆ Z → add (rightCap p W) V ⊆ Z →
      ∀ h : ℕ, h < d → (d:ℤ)-1-h < p.ℓ*g n p.b → Lower.Edge Z W d D n h) :
    ∃ A, AuxiliaryPieces D n d p W V A := by
  let L := leftCap p W
  let I := inner p B W
  let R := rightCap p W
  have sl := @stat_left D n d W p mask
  have si := @stat_inner D n d W p mask B sb
  have sr := @stat_right D n d W p mask
  have hn := p.hn
  have hu : 0 ≤ U0 n p.a := by unfold U0; positivity
  have gv : v n < g n p.b := by
    have hb := p.bpos
    have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ p.b by omega)
      (show 0 ≤ 500*T n by unfold T; omega)
    unfold g T v
    unfold T at h
    omega
  have vp := (hv.2.2 _ hv.2.1).1
  have gap := p.gap
  have origin := p.origin
  have tl := mul_nonneg p.lpos.le (show 0 ≤ g n p.b by omega)
  have ls : Separate L I V :=
    by_range (a := g n p.b) (b := 2*g n p.b)
      (fun _ hx => (sl hx).1.2.le) (fun _ hx => (si hx).1.1) hv (by omega)
  have lr : Separate L R V :=
    by_range (a := g n p.b) (b := E n d-p.ℓ*g n p.b)
      (fun _ hx => (sl hx).1.2.le) (fun _ hx => (sr hx).1.1) hv (by omega)
  have ir : Separate I R V :=
    by_range (a := 2*g n p.b+U0 n p.a) (b := E n d-p.ℓ*g n p.b)
      (fun _ hx => (si hx).1.2.le) (fun _ hx => (sr hx).1.1) hv gap
  refine ⟨L ∪ I ∪ R, direct_union (direct_union dl di ls) dr (separate_union lr ir),
    ?_, ⟨index p,count_index p,?_⟩,?_,?_⟩
  · obtain ⟨ol,er⟩ := ends p mask
    refine ⟨mem_union_left _ (mem_union_left _ ol),mem_union_right _ er,?_⟩
    intro x hx
    rcases mem_union.mp hx with li|r
    · rcases mem_union.mp li with l | i
      · have := (sl l).1
        omega
      · have := (si i).1
        omega
    · have := (sr r).1
      omega
  · intro x hx
    obtain ⟨y,z,hy,hz,rfl⟩ := decomp hx
    have zz := hv.2.2 z hz
    unfold v at zz
    rcases hy with l|i|r
    · obtain ⟨j,hj,a,b⟩ := (sl l).2
      refine ⟨oL n j,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hj)),?_⟩
      unfold T at b
      omega
    · obtain ⟨j,hj,a,b⟩ := (si i).2
      exact ⟨oI p j,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hj)),by omega⟩
    · obtain ⟨k,hk,a,b⟩ := (sr r).2
      refine ⟨oR p k,mem_union_right _ (mem_image_of_mem _ hk),a.trans (by omega),?_⟩
      unfold oR T
      omega
  · intro x hx
    obtain ⟨y,z,hy,hz,rfl⟩ := decomp hx
    have := hv.2.2 z hz
    rcases hy with l|i|r
    · have := (sl l).1
      left
      omega
    · have := (si i).1
      left
      omega
    · obtain ⟨k,hk,a,b⟩ := (sr r).2
      have ki := mem_seg.mp hk
      unfold oR at a
      exact Or.inr ⟨k,ki.1,ki.2,by omega,by omega⟩
  · intro Z sub h hd hh
    rcases hh with low | high
    · exact small Z (lift_sub (fun _ hx => mem_union_left _ (mem_union_right _ hx)) sub) h low
    · exact large Z (lift_sub (fun _ hx => mem_union_left _ (mem_union_left _ hx)) sub)
        (lift_sub (fun _ hx => mem_union_right _ hx) sub) h hd (by have := p.terminal;omega)

end Caps
open Caps

/-- Existence of the auxiliary source set, including the two endpoint
marks, all actual lag witnesses and a common bound for its block cover. -/
theorem aux_exists {M D n d : ℕ} {R S : Finset (Filler.Coord D)}
    {V X Y : Finset ℤ} {mask : Finset ℕ} (hd : 7 ≤ D) (hn : 100*D ≤ n)
    (aux : BudgetMask.Auxiliary D n mask) (p : Plan n d)
    (ti : Tile M D n R S V X Y) :
    ∃ A, AuxiliaryPieces D n d p mask V A := by
  obtain ⟨J,F,rfl,hJ,letters,labels,close⟩ := ti.digits_spec
  have hb : 0 < (p.b:ℤ) := by exact_mod_cast p.bpos
  obtain ⟨dl,dr,lg⟩ := long_edge (d:=d) (z:=12) (H:=6300) (B:=500)
    (E:=E n d) (b:=p.b) (ℓ:=p.ℓ) (T:=T n) (g:=g n p.b)
    hd hn aux letters ti.spanV labels close ti.first ti.last
    (by unfold E;omega) (by norm_num) (by norm_num) hb (by norm_num)
    (by unfold T;ring) rfl (by unfold v T;omega)
  have ht : 400*(n:ℤ) ≤ (n:ℤ)*p.N := by
    have hl := p.large
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  obtain ⟨B,sb,di,sm⟩ := short_edge (d:=d) p.a 29031431 4000 75600 p.N
    (w n) (2*g n p.b) hd hn p.apos hJ aux letters
    (by linarith) (by unfold w T; linarith) (by linarith [p.acov])
  apply combine p aux ti.spanV sb dl di dr _ lg
  intro Z sub h low
  apply sm Z sub h
  unfold h0 T at low
  linarith

#print axioms aux_exists
end Pack

