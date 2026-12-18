import Filler
import PlacementV4
import Rectangle

open Finset Filler
namespace Digits
variable {M D K : ℕ} {R S : Finset (Coord D)}

def X (M : ℕ) : Finset ℤ :=
  ((Rectangle.seg (1:ℤ) M).erase 2).erase ((M:ℤ)-1)

def Red (M : ℕ) (b : ℤ) : Prop := 4 ≤ b ∧ b ≤ M ∧ b%2 = 0
def Blue (M D : ℕ) (s : ℤ) : Prop := 0 ≤ s ∧ s ≤ 4*(D:ℤ)+M ∧ s%5 = 0

theorem X_card (hm : 10 ≤ M) : (X M).card = M-2 := by
  have h : (M:ℤ)-1 ∈ (Rectangle.seg (1:ℤ) M).erase 2 := by
    simp only [mem_erase,Rectangle.mem_seg]
    omega
  have k : (2:ℤ) ∈ Rectangle.seg (1:ℤ) M := by simp only [Rectangle.mem_seg]; omega
  rw [X,card_erase_of_mem h,card_erase_of_mem k,Rectangle.card_seg]
  omega

lemma X_run {x : ℤ} (l : 3 ≤ x) (u : x ≤ (M:ℤ)-2) : x ∈ X M := by
  simp only [X,mem_erase,Rectangle.mem_seg]
  omega

def green (x : ℤ) : ℤ := if x%2=0 then 0 else 3

theorem red_rep (hm : 10 ∣ M) {b g : ℤ} (hb : Red M b) (hg : g ∈ G) :
    b-g ∈ X M ∧ g = green (b-g) := by
  obtain ⟨t,rfl⟩ := hm
  simp only [X,mem_erase,Rectangle.mem_seg,green]
  simp only [Red,G,mem_insert,mem_singleton] at hb hg
  split <;> omega

theorem green_rep (hm : 10 ∣ M) {x : ℤ} (hx : x ∈ X M) :
    Red M (x+green x) ∧ green x ∈ G := by
  obtain ⟨t,rfl⟩ := hm
  simp only [X,mem_erase,Rectangle.mem_seg] at hx
  simp only [Red,G,mem_insert,mem_singleton,green]
  split <;> omega

lemma offset_bound {f : ℤ} (hf : f ∈ F D) : 0 ≤ f ∧ f ≤ 4*(D:ℤ) := by
  simp only [F,mem_insert,mem_singleton] at hf
  omega

lemma blue_unique (hm : 10 ∣ M) (hd : D = 6*M+6)
    {s t f g : ℤ} (hs : Blue M D s) (ht : Blue M D t)
    (hf : f ∈ F D) (hg : g ∈ F D) (e : s-f = t-g) : f=g ∧ s=t := by
  obtain ⟨k,rfl⟩ := hm
  subst D
  simp only [Blue,F,mem_insert,mem_singleton] at hs ht hf hg
  omega

def gold (D : ℕ) (x : ℤ) : ℤ := ((-x)%5)*(D:ℤ)

theorem gold_rep (hm : 10 ∣ M) (hd : D = 6*M+6) {x : ℤ} (hx : x ∈ X M) :
    Blue M D (x+gold D x) ∧ gold D x ∈ F D := by
  obtain ⟨t,rfl⟩ := hm
  subst D
  simp only [X,mem_erase,Rectangle.mem_seg] at hx
  have e : (-x)%5=0 ∨ (-x)%5=1 ∨ (-x)%5=2 ∨ (-x)%5=3 ∨ (-x)%5=4 := by omega
  unfold gold
  simp only [Blue,F,mem_insert,mem_singleton]
  rcases e with e|e|e|e|e <;> rw [e] <;> omega

#print axioms X_card
#print axioms red_rep
#print axioms green_rep
#print axioms blue_unique
#print axioms gold_rep

/-- D and both fill sets, with exactly the hypotheses used at a rare residue. -/
structure Good (M D : ℕ) (R S : Finset (Coord D)) : Prop where
  big : 10 ≤ M
  ten : 10 ∣ M
  eq : D = 6*M+6
  left : R ⊆ vertices D
  right : S ⊆ vertices D
  ban : Avoid R S (cross D)

def Rbase (M : ℕ) (R : Finset (Coord D)) (b u : ℤ) : Prop :=
  (Red M b ∧ u=0) ∨ ∃ r ∈ R, b = val r

def Sbase (M : ℕ) (S : Finset (Coord D)) (s : ℤ) : Prop :=
  Blue M D s ∨ ∃ r ∈ S, s = val r

lemma filler_spin {T : Finset (Coord D)} (ha : T ⊆ vertices D)
    {r : ℤ} (hr : ∃ x ∈ T, r = val x) :
    10*(D:ℤ) ≤ r ∧ r < 90*(D:ℤ) := by
  obtain ⟨x,hx,rfl⟩ := hr
  have h := (mem_filter.mp (ha hx)).2
  unfold Filler.val
  omega

lemma low_bounds (h : Good M D R S) {b u s f g : ℤ}
    (hb : Rbase M R b u) (hs : Sbase M S s) (hf : f ∈ F D) (hg : g ∈ G) :
    -(100*(D:ℤ)) < s+g-(b+f) ∧ s+g-(b+f) < 100*(D:ℤ) := by
  have hd := h.eq
  have hm := h.big
  have r : 0 ≤ b ∧ b < 90*(D:ℤ) := by
    rcases hb with ⟨⟨_,_,_⟩,_⟩|hr
    · omega
    have := filler_spin h.left hr
    omega
  have t : 0 ≤ s ∧ s < 90*(D:ℤ) := by
    rcases hs with ⟨_,_,_⟩|hr
    · omega
    have := filler_spin h.right hr
    omega
  have := offset_bound hf
  simp only [G,mem_insert,mem_singleton] at hg
  omega

lemma exclude_fillers (h : Good M D R S) {b u s f g : ℤ}
    (hb : Rbase M R b u) (hs : Sbase M S s) (hf : f ∈ F D) (hg : g ∈ G)
    (he : s+g = b+f) : Red M b ∧ u=0 ∧ Blue M D s := by
  have hd := h.eq
  have hm := h.big
  have hf' := offset_bound hf
  have hg' : 0 ≤ g ∧ g ≤ 3 := by simp only [G,mem_insert,mem_singleton] at hg; omega
  rcases hb with ⟨hb,hu⟩|hr <;> rcases hs with hs|ht
  · exact ⟨hb,hu,hs⟩
  · have := filler_spin h.right ht
    unfold Red at hb
    omega
  · have := filler_spin h.left hr
    unfold Blue at hs
    omega
  · obtain ⟨r,hr,rfl⟩ := hr
    obtain ⟨s,hs,rfl⟩ := ht
    exact (h.ban r hr s hs (f-g) ((cross_iff _).mpr ⟨f,hf,g,hg,rfl⟩)
      ⟨0,by rw [zero_mul]; omega⟩).elim

def p (D : ℕ) : ℤ := 100*(D:ℤ)
def n (D K : ℕ) : ℤ := p D * K

def Rfull (M K : ℕ) (R : Finset (Coord D)) (b : ℤ) : Prop :=
  ∃ y u : ℤ, Rbase M R y u ∧ 0 ≤ u ∧ u < K ∧ b=y+p D*u

def Sfull (M K : ℕ) (S : Finset (Coord D)) (s : ℤ) : Prop :=
  ∃ y u : ℤ, Sbase M S y ∧ 0 ≤ u ∧ u < K ∧ s=y+p D*u

structure Solution where
  b : ℤ
  s : ℤ
  f : ℤ
  g : ℤ
  i : ℤ
  j : ℤ
  e : ℤ
  deriving DecidableEq

def valid (M K : ℕ) (R S : Finset (Coord D)) (z a : ℤ) (w : Solution) : Prop :=
  Rfull M K R w.b ∧ Sfull M K S w.s ∧ w.f ∈ F D ∧ w.g ∈ G ∧
  0 ≤ w.i ∧ w.i < 5 ∧ 0 ≤ w.j ∧ w.j < z ∧
  w.s+n D K*z*w.i+n D K*w.j+w.g-w.b-w.f = a+5*z*n D K*w.e

def rare (D K : ℕ) (t z i j : ℤ) : ℤ := p D*t+n D K*j+n D K*z*i

def code (D : ℕ) (t i j x : ℤ) : Solution :=
  ⟨x+green x, p D*t+x+gold D x, gold D x, green x, i, j, 0⟩

variable {t z i j x : ℤ}

lemma valid_code (h : Good M D R S)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) (hx : x ∈ X M) :
    valid M K R S z (rare D K t z i j) (code D t i j x) := by
  obtain ⟨hb,hg⟩ := green_rep h.ten hx
  obtain ⟨hs,hf⟩ := gold_rep h.ten h.eq hx
  refine ⟨⟨x+green x,0,Or.inl ⟨hb,rfl⟩,le_rfl,by omega,?_⟩,
    ⟨x+gold D x,t,Or.inl hs,ht,ht',?_⟩,hf,hg,hi,hi',hj,hj',?_⟩ <;>
    simp only [code,rare] <;> ring

/-- In the designated orientation every solution has zero carry, the
prescribed two higher digits, and the special-digit representation. -/
theorem only_code (h : Good M D R S)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) {w : Solution}
    (hw : valid M K R S z (rare D K t z i j) w) :
    ∃ x ∈ X M, w = code D t i j x := by
  obtain ⟨b,s,f,g,I,J,e⟩ := w
  simp only [valid,rare] at hw
  obtain ⟨⟨b₀,u,hb,_,_,rfl⟩,⟨s₀,v,hs,hv,hv',rfl⟩,hf,hg,hI,hI',hJ,hJ',eq⟩ := hw
  have hp : 0 < p D := by have := h.eq; unfold p; omega
  obtain ⟨l,r⟩ := low_bounds h hb hs hf hg
  have step : p D*(v+K*(z*I+J))+(s₀+g) =
      p D*(t+K*(z*i+j+5*z*e)+u)+(b₀+f) := by
    unfold n at eq
    linarith only [eq]
  obtain ⟨e₁,e₂⟩ := PlacementV4.lowUnique _ _ _ _ _ hp l r step
  obtain ⟨red,rfl,blue⟩ := exclude_fillers h hb hs hf hg e₂
  have hK : 0 < (K:ℤ) := by omega
  have hZ : 0 < z := by omega
  have e₃ := PlacementV4.lowUnique (K:ℤ) (z*I+J) (z*i+j+5*z*e) v t hK
    (by omega) (by omega) (by linarith only [e₁])
  have e₄ := PlacementV4.lowUnique z I (i+5*e) J j hZ
    (by omega) (by omega) (by linarith only [e₃.1])
  have fe : e=0 := by omega
  have fi : I=i := by omega
  have fj : J=j := e₄.2
  have fv : v=t := e₃.2
  obtain ⟨hx,hg'⟩ := red_rep h.ten red hg
  obtain ⟨hs',hf'⟩ := gold_rep h.ten h.eq hx
  obtain ⟨ef,es⟩ := blue_unique h.ten h.eq blue hs' hf hf' (by omega)
  refine ⟨b₀-g,hx,?_⟩
  unfold code
  rw [fi,fj,fe,fv,← hg',← ef,mul_zero]
  congr 1 <;> omega

def solutions (M D : ℕ) (t i j : ℤ) := (X M).image (code D t i j)

lemma code_injective (D : ℕ) (t i j : ℤ) : Function.Injective (code D t i j) := by
  intro x y h
  have hb := congrArg Solution.b h
  have hg := congrArg Solution.g h
  simp only [code] at hb hg
  omega

theorem exact_count (h : Good M D R S)
    (ht : 0 ≤ t) (ht' : t < K) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < z) :
    (solutions M D t i j).card = M-2 ∧
    ∀ w, w ∈ solutions M D t i j ↔ valid M K R S z (rare D K t z i j) w := by
  constructor
  · rw [solutions,card_image_of_injective _ (code_injective D t i j),X_card h.big]
  intro w
  constructor
  · intro hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact valid_code h ht ht' hi hi' hj hj' hx
  intro hw
  obtain ⟨x,hx,rfl⟩ := only_code h ht ht' hi hi' hj hj' hw
  exact mem_image.mpr ⟨x,hx,rfl⟩

#print axioms exclude_fillers
#print axioms valid_code
#print axioms only_code
#print axioms exact_count

/-- Special plus-endpoint low offsets. -/
def plusDigit (D : ℕ) (x : ℤ) := x+green x+gold D x

lemma special_bounds (h : Good M D R S) (hx : x ∈ X M) :
    1 ≤ plusDigit D x ∧ plusDigit D x < 9*(D:ℤ) := by
  obtain ⟨⟨_,_,_⟩,_⟩ := green_rep h.ten hx
  obtain ⟨_,hf⟩ := gold_rep h.ten h.eq hx
  have := offset_bound hf
  have hd := h.eq
  unfold plusDigit
  omega

lemma red_sep (h : Good M D R S) {b b' f f' : ℤ}
    (hb : Red M b) (hb' : Red M b') (hf : f ∈ F D) (hf' : f' ∈ F D)
    (eq : |b+f-(b'+f')| ≤ 1) : b=b' ∧ f=f' := by
  have hd := h.eq
  simp only [Red,F,mem_insert,mem_singleton] at hb hb' hf hf'
  rw [abs_le] at eq
  omega

lemma blue_sep {s s' g g' : ℤ}
    (hs : Blue M D s) (hs' : Blue M D s') (hg : g ∈ G) (hg' : g' ∈ G)
    (eq : |s+g-(s'+g')| ≤ 1) : s=s' ∧ g=g' := by
  simp only [Blue,G,mem_insert,mem_singleton] at hs hs' hg hg'
  rw [abs_le] at eq
  omega

theorem plus_separated (h : Good M D R S) {y : ℤ} (hx : x ∈ X M)
    (hy : y ∈ X M) (he : |plusDigit D x - plusDigit D y| ≤ 1) : x=y := by
  obtain ⟨hb,hg⟩ := green_rep h.ten hx
  obtain ⟨hb',hg'⟩ := green_rep h.ten hy
  obtain ⟨hs,hf⟩ := gold_rep h.ten h.eq hx
  obtain ⟨hs',hf'⟩ := gold_rep h.ten h.eq hy
  have b := red_sep h hb hb' hf hf' he
  unfold plusDigit at he
  have g := blue_sep hs hs' hg hg' (by rw [abs_le] at he ⊢; omega)
  omega

theorem plus_card (h : Good M D R S) (l : ℤ) :
    ((X M).image fun x => l+plusDigit D x).card = M-2 := by
  rw [card_image_of_injOn,X_card h.big]
  intro x hx y hy e
  apply plus_separated h hx hy
  dsimp at e
  rw [abs_le]
  omega

lemma near_copy (h : Good M D R S) (hx : x ∈ X M)
    {u v y : ℤ} (lo : 0 ≤ y) (hi : y ≤ 94*(D:ℤ))
    (near : |p D*u+plusDigit D x-(p D*v+y)| ≤ 1) :
    u=v ∧ |plusDigit D x-y| ≤ 1 := by
  have h1 := special_bounds h hx
  have hd := h.eq
  have e : -1 ≤ p D*u+plusDigit D x-(p D*v+y) ∧
      p D*u+plusDigit D x-(p D*v+y) ≤ 1 := abs_le.mp near
  let a := p D*u+plusDigit D x-(p D*v+y)
  have ab : -1 ≤ a ∧ a ≤ 1 := e
  have eq : p D*u+plusDigit D x = p D*v+(y+a) := by unfold a; ring
  have t := PlacementV4.lowUnique _ _ _ _ _ (show 0 < p D by unfold p;omega)
    (show -p D < plusDigit D x-(y+a) by unfold p;omega)
    (show plusDigit D x-(y+a) < p D by unfold p;omega) eq
  exact ⟨t.1,abs_le.mpr (by omega)⟩

/-- Isolation against every R+F mark with any integer copy shift, including
all red fillers. -/
theorem plus_isolated_left (h : Good M D R S) (hx : x ∈ X M)
    {u v b f : ℤ} (hb : Rfull M K R b) (hf : f ∈ F D)
    (near : |p D*u+plusDigit D x-(p D*v+b+f)| ≤ 1) :
    p D*u+plusDigit D x = p D*v+b+f := by
  obtain ⟨y,l,hy,_,_,rfl⟩ := hb
  have hd := h.eq
  have hf' := offset_bound hf
  have lim : 0 ≤ y ∧ y < 90*(D:ℤ) := by
    rcases hy with ⟨⟨_,_,_⟩,_⟩|hr
    · omega
    have := filler_spin h.left hr
    omega
  rw [show p D*v+(y+p D*l)+f = p D*(v+l)+(y+f) by ring] at near ⊢
  obtain ⟨rfl',hit⟩ := near_copy h hx (y:=y+f) (by omega) (by omega) near
  rw [rfl']
  rcases hy with ⟨hy,_⟩|hr
  · have b := (green_rep h.ten hx).1
    have a := (gold_rep h.ten h.eq hx).2
    obtain ⟨m,n'⟩ := red_sep h b hy a hf hit
    rw [plusDigit,m,n']
  have := filler_spin h.left hr
  have := special_bounds h hx
  rw [abs_le] at hit
  omega

/-- Isolation against every S+G mark with any integer copy shift. -/
theorem plus_isolated_right (h : Good M D R S) (hx : x ∈ X M)
    {u v s g : ℤ} (hs : Sfull M K S s) (hg : g ∈ G)
    (near : |p D*u+plusDigit D x-(p D*v+s+g)| ≤ 1) :
    p D*u+plusDigit D x = p D*v+s+g := by
  obtain ⟨y,l,hy,_,_,rfl⟩ := hs
  have hd := h.eq
  have hg' : 0 ≤ g ∧ g ≤ 3 := by simp only [G,mem_insert,mem_singleton] at hg; omega
  have lim : 0 ≤ y ∧ y < 90*(D:ℤ) := by
    rcases hy with ⟨_,_,_⟩|hr
    · omega
    have := filler_spin h.right hr
    omega
  rw [show p D*v+(y+p D*l)+g = p D*(v+l)+(y+g) by ring] at near ⊢
  obtain ⟨rfl',hit⟩ := near_copy h hx (y:=y+g) (by omega) (by omega) near
  rw [rfl']
  rcases hy with hy|hr
  · have a := (green_rep h.ten hx).2
    have b := (gold_rep h.ten h.eq hx).1
    rw [show plusDigit D x=x+gold D x+green x by unfold plusDigit; ring] at hit ⊢
    obtain ⟨m,n'⟩ := blue_sep b hy a hg hit
    rw [m,n']
  have := filler_spin h.right hr
  have := special_bounds h hx
  rw [abs_le] at hit
  omega

#print axioms X_run
#print axioms plus_separated
#print axioms plus_card
#print axioms plus_isolated_left
#print axioms plus_isolated_right

/-- Exact plus and reflected endpoints before the common middle lift. -/
theorem endpoints (D K : ℕ) (A B C v t z i j x : ℤ) :
    let w := code D t i j x
    let a := rare D K t z i j
    A+w.b+(B+w.f) = A+B+plusDigit D x ∧
    (w.s+n D K*z*w.i)+(C+n D K*w.j+w.g) = C+a+plusDigit D x ∧
    A+w.b+v-(C+n D K*w.j+w.g) = A+v-C+x-n D K*j ∧
    (w.s+n D K*z*w.i)+v-(B+w.f) = v-B+a+x-n D K*j := by
  simp only [code,rare,plusDigit]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem reflected_run (h : Good M D R S) {k : ℤ} (hk : |k| < (M:ℤ)/4) :
    (M:ℤ)/2+k ∈ X M := by
  have := h.big
  rw [abs_lt] at hk
  apply X_run <;> omega

lemma offset (h : Good M D R S) {T : Finset ℤ} (ht : T=F D ∨ T=G)
    {f : ℤ} (hf : f ∈ T) : 0 ≤ f ∧ f ≤ 4*(D:ℤ) := by
  have hd := h.eq
  rcases ht with rfl|rfl
  · exact offset_bound hf
  simp only [G,mem_insert,mem_singleton] at hf
  omega

lemma red_direct (h : Good M D R S) {T : Finset ℤ} (ht : T=F D ∨ T=G)
    {b b' f f' : ℤ} (hb : Red M b) (hb' : Red M b')
    (hf : f ∈ T) (hf' : f' ∈ T) (he : b+f=b'+f') : b=b' ∧ f=f' := by
  rcases ht with rfl|rfl
  · exact red_sep h hb hb' hf hf' (by rw [he]; norm_num)
  simp only [Red,G,mem_insert,mem_singleton] at hb hb' hf hf'
  omega

lemma blue_direct (h : Good M D R S) {T : Finset ℤ} (ht : T=F D ∨ T=G)
    {b b' f f' : ℤ} (hb : Blue M D b) (hb' : Blue M D b')
    (hf : f ∈ T) (hf' : f' ∈ T) (he : b+f=b'+f') : b=b' ∧ f=f' := by
  rcases ht with rfl|rfl
  · have := blue_unique h.ten h.eq hb hb' hf' hf (by omega)
    omega
  exact blue_sep hb hb' hf hf' (by rw [he]; norm_num)

/-- If copies of two low sums agree up to any n-period translation, the
translation vanishes and the full digits and offsets agree separately. -/
lemma full_direct (h : Good M D R S) {T : Finset ℤ} (ht : T=F D ∨ T=G)
    {U : Finset (Coord D)} (hu : U ⊆ vertices D) (ha : Avoid U U (same D))
    {P : ℤ → Prop} (lim : ∀ b, P b → 0 ≤ b ∧ b ≤ 4*(D:ℤ)+M)
    (uniq : ∀ b b' f f', P b → P b' → f ∈ T → f' ∈ T → b+f=b'+f' → b=b' ∧ f=f')
    {b b' f f' u v k : ℤ}
    (hb : P b ∨ ∃ x ∈ U, b = Filler.val x)
    (hb' : P b' ∨ ∃ x ∈ U, b' = Filler.val x)
    (hf : f ∈ T) (hf' : f' ∈ T) (hl : 0 ≤ u) (hr : u < K)
    (hl' : 0 ≤ v) (hr' : v < K)
    (he : b+p D*u+f = b'+p D*v+f'+k*n D K) :
    k=0 ∧ u=v ∧ b=b' ∧ f=f' := by
  have hd := h.eq
  have hbds (a : ℤ) (ha : P a ∨ ∃ x ∈ U, a = Filler.val x) :
      0 ≤ a ∧ a < 90*(D:ℤ) := by
    rcases ha with h₁|h₁
    · have := lim a h₁
      omega
    have := filler_spin hu h₁
    omega
  have hp : 0 < p D := by unfold p;omega
  have h₁ := hbds b hb
  have h₂ := hbds b' hb'
  have h₃ := offset h ht hf
  have h₄ := offset h ht hf'
  unfold n at he
  obtain ⟨q,e⟩ := PlacementV4.lowUnique (p D) u (v+(K:ℤ)*k) (b+f) (b'+f') hp
    (by unfold p;omega) (by unfold p;omega) (by linarith only [he])
  have kv := PlacementV4.lowUnique (K:ℤ) 0 k u v (by omega)
    (by omega) (by omega) (by linarith only [q])
  refine ⟨kv.1.symm,kv.2,?_⟩
  rcases hb with a|a <;> rcases hb' with a'|a'
  · exact uniq _ _ _ _ a a' hf hf' e
  · have := lim b a
    have := filler_spin hu a'
    omega
  · have := lim b' a'
    have := filler_spin hu a
    omega
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,rfl⟩ := a'
  have id := Filler.direct hu ha ht hx hy hf hf' ⟨0,by rw [zero_mul,add_zero];exact e⟩
  exact ⟨congrArg Filler.val id.1,id.2⟩

theorem R_direct (h : Good M D R S) (ha : Avoid R R (same D))
    {T : Finset ℤ} (ht : T=F D ∨ T=G)
    {b b' f f' k : ℤ} (hb : Rfull M K R b) (hb' : Rfull M K R b')
    (hf : f ∈ T) (hf' : f' ∈ T) (he : b+f=b'+f'+k*n D K) :
    k=0 ∧ b=b' ∧ f=f' := by
  obtain ⟨b,u,hu,h₁,h₂,rfl⟩ := hb
  obtain ⟨b',v,hv,h₃,h₄,rfl⟩ := hb'
  have lb (a : ℤ) (r : Red M a) : 0 ≤ a ∧ a ≤ 4*(D:ℤ)+M := by unfold Red at r;omega
  obtain ⟨e,rfl,rfl,c⟩ := full_direct h ht h.left ha lb
    (fun _ _ _ _ => red_direct h ht)
    (hu.imp And.left id) (hv.imp And.left id) hf hf' h₁ h₂ h₃ h₄ he
  exact ⟨e,rfl,c⟩

theorem S_direct (h : Good M D R S) (ha : Avoid S S (same D))
    {T : Finset ℤ} (ht : T=F D ∨ T=G)
    {s s' f f' k : ℤ} (hs : Sfull M K S s) (hs' : Sfull M K S s')
    (hf : f ∈ T) (hf' : f' ∈ T) (he : s+f=s'+f'+k*n D K) :
    k=0 ∧ s=s' ∧ f=f' := by
  obtain ⟨b,u,hu,h₁,h₂,rfl⟩ := hs
  obtain ⟨b',v,hv,h₃,h₄,rfl⟩ := hs'
  have lb (a : ℤ) (r : Blue M D a) : 0 ≤ a ∧ a ≤ 4*(D:ℤ)+M := ⟨r.1,r.2.1⟩
  obtain ⟨e,rfl,rfl,c⟩ := full_direct h ht h.right ha lb
    (fun _ _ _ _ => blue_direct h ht) hu hv hf hf' h₁ h₂ h₃ h₄ he
  exact ⟨e,rfl,c⟩

#print axioms endpoints
#print axioms reflected_run
#print axioms R_direct
#print axioms S_direct
end Digits
