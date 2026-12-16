import PlacementV4
import Equal
import BudgetMask

/-!
Ordinary integer distances in a direct sum. The temporary quadruples
record two representations; no reduction modulo a period occurs here.
The two factors of a reflected pair use the opposite low labels.
-/
open Finset PlacementV4 Joint.Runs

namespace DirectPair

def add (U V : Finset ℤ) : Finset ℤ := (U ×ˢ V).image fun p => p.1+p.2

def rev (V : Finset ℤ) (v : ℤ) : Finset ℤ := V.image fun x => v-x

def cross (X Y : Finset ℤ) (t : ℤ) := X.filter fun x => x+t ∈ Y

def reps (U V W Z : Finset ℤ) (t : ℤ) :=
  ((U ×ˢ V) ×ˢ (W ×ˢ Z)).filter fun p => p.1.1+p.1.2+t = p.2.1+p.2.2

lemma mem_add {U V : Finset ℤ} {a : ℤ} :
    a ∈ add U V ↔ ∃ x ∈ U, ∃ y ∈ V, x+y=a := by
  simp [add, mem_image, mem_product, and_assoc]

lemma put {U V : Finset ℤ} {x y : ℤ} (hx : x ∈ U) (hy : y ∈ V) : x+y ∈ add U V :=
  mem_add.mpr ⟨x,hx,y,hy,rfl⟩

lemma flip {V : Finset ℤ} (v : ℤ) {b : ℤ} (hb : b ∈ V) : v-b ∈ rev V v :=
  mem_image.mpr ⟨b,hb,rfl⟩

lemma mem_rev {V : Finset ℤ} {b v : ℤ} : b ∈ rev V v ↔ v-b ∈ V := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    simpa using hc
  · intro h
    exact mem_image.mpr ⟨v-b,h,by omega⟩

theorem size {U V : Finset ℤ} (h : Direct U V) :
    (add U V).card = U.card * V.card := by
  unfold add
  rw [card_image_of_injOn, card_product]
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hz e
  obtain ⟨a,b⟩ := mem_product.mp hx
  obtain ⟨c,d⟩ := mem_product.mp hz
  change x+y=z+w at e
  have := h x a z c y b w d e
  exact Prod.ext this (show y=w by omega)

lemma exact_reps {U V W Z : Finset ℤ} (h : Direct U V) (g : Direct W Z) (t : ℤ) :
    (reps U V W Z t).card = (cross (add U V) (add W Z) t).card := by
  apply card_bij (fun p _ => p.1.1+p.1.2)
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ hp
    simp only [reps,mem_filter,mem_product] at hp
    exact mem_filter.mpr ⟨put hp.1.1.1 hp.1.1.2,hp.2.symm ▸ put hp.1.2.1 hp.1.2.2⟩
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ hp ⟨⟨a',b'⟩,⟨x',y'⟩⟩ hq eq
    simp only [reps,mem_filter,mem_product] at hp hq
    change a+b = a'+b' at eq
    have e₁ := h a hp.1.1.1 a' hq.1.1.1 b hp.1.1.2 b' hq.1.1.2 eq
    have e₂ := g x hp.1.2.1 x' hq.1.2.1 y hp.1.2.2 y' hq.1.2.2 (by omega)
    simp only [Prod.mk.injEq]
    omega
  · intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨c,hc,d,hd,e⟩ := mem_add.mp hy
    exact ⟨((a,b),(c,d)),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨ha,hb⟩,mem_product.mpr ⟨hc,hd⟩⟩,e.symm⟩,rfl⟩

/-- Swap the V labels. This involution works for signed integer lags,
including zero, and for pairs restricted to designated subblocks. -/
theorem swap_labels (U V W Z : Finset ℤ) (v t : ℤ) :
    (reps U V W Z t).card = (reps U (rev Z v) W (rev V v) t).card := by
  let f := fun p : (ℤ × ℤ) × (ℤ × ℤ) => ((p.1.1,v-p.2.2),(p.2.1,v-p.1.2))
  apply card_bij' (fun p _ => f p) (fun p _ => f p)
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ hp
    simp only [f,reps,mem_filter,mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,flip v hp.1.2.2⟩,⟨hp.1.2.1,flip v hp.1.1.2⟩⟩, by omega⟩
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ hp
    simp only [f,reps,mem_filter,mem_product,mem_rev] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1,hp.1.2.2⟩,⟨hp.1.2.1,hp.1.1.2⟩⟩,by omega⟩
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ _
    simp [f]
  · rintro ⟨⟨a,b⟩,⟨x,y⟩⟩ _
    simp [f]

theorem cross_transfer {U V W Z : Finset ℤ} (v t : ℤ)
    (a : Direct U V) (b : Direct W Z) (c : Direct U Z) (d : Direct W V) :
    (cross (add U V) (add W Z) t).card =
      (cross (add U (rev Z v)) (add W (rev V v)) t).card := by
  exact (exact_reps a b t).symm.trans ((swap_labels U V W Z v t).trans
    (exact_reps (reflectedDirect U Z v c) (reflectedDirect W V v d) t))

theorem homometric {U V : Finset ℤ} (v : ℤ) (h : Direct U V) (t : ℕ) :
    (starts (add U V) t).card = (starts (add U (rev V v)) t).card :=
  cross_transfer v t h h h h

#print axioms size
#print axioms swap_labels
#print axioms cross_transfer
#print axioms homometric

def Span (X : Finset ℤ) (r : ℤ) : Prop :=
  0 ∈ X ∧ r ∈ X ∧ ∀ a ∈ X, 0 ≤ a ∧ a ≤ r

def Complete (X : Finset ℤ) (d : ℕ) : Prop := ∀ t < d, 1 ≤ (starts X t).card

structure Valid (A B : Finset ℤ) (d : ℕ) (Q : ℝ) : Prop where
  endA : Span A ((d:ℤ)-1)
  endB : Span B ((d:ℤ)-1)
  completeA : Complete A d
  completeB : Complete B d
  equal : ∀ t : ℕ, (starts A t).card = (starts B t).card
  count : A.card = B.card
  sizeA : A.card ≤ d
  sizeB : B.card ≤ d
  capA : (A.card:ℝ)^2 ≤ Q*d
  capB : (B.card:ℝ)^2 ≤ Q*d

theorem span_rev {V : Finset ℤ} {v : ℤ} (h : Span V v) : Span (rev V v) v := by
  refine ⟨mem_rev.mpr (by simpa using h.2.1),mem_rev.mpr (by simpa using h.1),?_⟩
  intro x hx
  have := h.2.2 _ (mem_rev.mp hx)
  omega

theorem span_add {U V : Finset ℤ} {E v : ℤ} (hu : Span U E) (hv : Span V v) :
    Span (add U V) (E+v) := by
  refine ⟨by simpa using put hu.1 hv.1,put hu.2.1 hv.2.1,?_⟩
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  have := hu.2.2 a ha
  have := hv.2.2 b hb
  omega

theorem bounded {A : Finset ℤ} {d : ℕ} (ha : Span A ((d:ℤ)-1)) : A.card ≤ d := by
  have le : A.card ≤ (range d).card := by
    refine card_le_card_of_injOn Int.toNat ?_ ?_
    · intro x hx
      have := ha.2.2 x hx
      exact mem_range.mpr (by omega)
    · intro x hx y hy e
      have a := ha.2.2 x hx
      have b := ha.2.2 y hy
      omega
  simpa using le

lemma zero_lag (A : Finset ℤ) : starts A 0 = A := by
  ext x
  simp [starts]

/-- A proof of coverage on either orientation suffices for both.
The cap is an inequality and the zero-lag multiplicity is the size. -/
theorem valid {U V : Finset ℤ} {v : ℤ} {d : ℕ} {Q : ℝ}
    (h : Direct U V) (hu : Span U ((d:ℤ)-1-v)) (hv : Span V v)
    (cover : Complete (add U V) d) (cap : ((add U V).card:ℝ)^2 ≤ Q*d) :
    Valid (add U V) (add U (rev V v)) d Q := by
  have a : Span (add U V) ((d:ℤ)-1) := by simpa using span_add hu hv
  have b : Span (add U (rev V v)) ((d:ℤ)-1) := by simpa using span_add hu (span_rev hv)
  have eq := homometric v h
  have sz : (add U V).card = (add U (rev V v)).card := by simpa only [zero_lag] using eq 0
  refine ⟨a,b,cover,?_,eq,sz,bounded a,bounded b,cap,?_⟩
  · intro t ht
    rw [← eq t]
    exact cover t ht
  · rw [← sz]
    exact cap

/-- Interval cover of the ordinary output suffices. No count of the
reflected output or cap on its cardinality needs to be assumed. -/
theorem valid_of_cover {U V I : Finset ℤ} {v : ℤ} {d n N b P D : ℕ} {Q C : ℝ}
    (h : Direct U V) (hu : Span U ((d:ℤ)-1-v)) (hv : Span V v)
    (cover : Complete (add U V) d)
    (hb : b ≤ N) (hi : I.card ≤ 2*N + P*b)
    (hcov : ∀ x ∈ add U V, ∃ a ∈ I, a ≤ x ∧ x < a+(D : ℤ)*n)
    (hfit : n*N^2 ≤ d)
    (hC : (((2+P)*D : ℕ) : ℝ)^2 ≤ C) (hQ : C*n ≤ Q) :
    Valid (add U V) (add U (rev V v)) d Q :=
  valid h hu hv cover (coveredBudget _ I n N b P D d Q C hb hi hcov hfit hC hQ)

#print axioms valid
#print axioms valid_of_cover

/-! ## Placement by blocks and low digits -/

def Separate (L R V : Finset ℤ) : Prop :=
  ∀ x ∈ add L V, x ∉ add R V

lemma direct_union {L R V : Finset ℤ}
    (hl : Direct L V) (hr : Direct R V) (sep : Separate L R V) :
    Direct (L ∪ R) V := by
  intro x hx y hy a ha b hb eq
  rcases mem_union.mp hx with xl|xr <;> rcases mem_union.mp hy with yl|yr
  · exact hl x xl y yl a ha b hb eq
  · exact False.elim (sep _ (put xl ha) (eq.symm ▸ put yr hb))
  · exact False.elim (sep _ (put yl hb) (eq ▸ put xr ha))
  · exact hr x xr y yr a ha b hb eq

lemma separate_union {L R S V : Finset ℤ} (l : Separate L S V) (r : Separate R S V) :
    Separate (L ∪ R) S V := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  rcases mem_union.mp ha with hl|hr
  · exact l _ (put hl hb)
  · exact r _ (put hr hb)

/-- Left cap, short blocks, main blocks, right cap. Main and right need
only be disjoint, not ordered. No separation of the reflected blocks
is needed for the homometry argument. -/
theorem assemble {L S M R V : Finset ℤ}
    (dl : Direct L V) (ds : Direct S V) (dm : Direct M V) (dr : Direct R V)
    (ls : Separate L S V) (lm : Separate L M V) (lr : Separate L R V)
    (sm : Separate S M V) (sr : Separate S R V) (mr : Separate M R V) :
    Direct (L ∪ S ∪ M ∪ R) V :=
  direct_union (direct_union (direct_union dl ds ls) dm (separate_union lm sm)) dr
    (separate_union (separate_union lr sr) mr)

lemma by_range {L R V : Finset ℤ} {a b v : ℤ}
    (hl : ∀ x ∈ L, x ≤ a) (hr : ∀ y ∈ R, b ≤ y)
    (hv : Span V v) (sep : a+v<b) : Separate L R V := by
  intro t ht hu
  obtain ⟨x,hx,u,hu',rfl⟩ := mem_add.mp ht
  obtain ⟨y,hy,w,hw,e⟩ := mem_add.mp hu
  have := hl x hx
  have := hr y hy
  have := hv.2.2 u hu'
  have := hv.2.2 w hw
  omega

lemma direct_translate {U V : Finset ℤ} (a : ℤ) (h : Direct U V) :
    Direct (U.image fun x => a+x) V := by
  intro x hx y hy b hb c hc e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have := h i hi j hj b hb c hc (by omega)
  omega

/-- Repeated separated copies of a common direct block. -/
theorem direct_copies {I U V : Finset ℤ} {a b : ℤ}
    (h : Direct U V) (rangeUV : ∀ x ∈ add U V, a ≤ x ∧ x ≤ b)
    (gap : ∀ i ∈ I, ∀ j ∈ I, i < j → b-a < j-i) :
    Direct (add I U) V := by
  intro x hx y hy m hm n hn e
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_add.mp hx
  obtain ⟨j,hj,w,hw,rfl⟩ := mem_add.mp hy
  have := rangeUV _ (put hu hm)
  have := rangeUV _ (put hw hn)
  have eq : i=j := by
    rcases lt_trichotomy i j with l|l|l
    · have := gap i hi j hj l
      omega
    · exact l
    · have := gap j hj i hi l
      omega
  have := h u hu w hw m hm n hn (by omega)
  omega

def digits (n : ℤ) (I : Finset ℤ) (B : ℤ → Finset ℤ) : Finset ℤ :=
  I.biUnion (fun i => (B i).image (fun x => n*i+x))

lemma mem_digits {n t : ℤ} {I : Finset ℤ} {B : ℤ → Finset ℤ} :
    t ∈ digits n I B ↔ ∃ i ∈ I, ∃ x ∈ B i, n*i+x=t := by
  simp [digits,mem_biUnion]

/-- Coarse groups may have different low digit sets. Their low pair
sums must lie in a common interval of diameter below n. This covers
both W+F,W+G and the translated low sets F-W,G-W at the right cap. -/
theorem direct_digits {n lo : ℤ} {I J : Finset ℤ} {A B : ℤ → Finset ℤ}
    (hn : 0 < n) (coarse : Direct I J)
    (fine : ∀ i ∈ I, ∀ j ∈ J, Direct (A i) (B j))
    (bounds : ∀ i ∈ I, ∀ j ∈ J, ∀ x ∈ add (A i) (B j), lo ≤ x ∧ x < lo+n) :
    Direct (digits n I A) (digits n J B) := by
  intro x hx y hy b hb c hc eq
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_digits.mp hx
  obtain ⟨k,hk,w,hw,rfl⟩ := mem_digits.mp hy
  obtain ⟨j,hj,r,hr,rfl⟩ := mem_digits.mp hb
  obtain ⟨l,hl,s,hs,rfl⟩ := mem_digits.mp hc
  have hr₁ := bounds i hi j hj _ (put hu hr)
  have hr₂ := bounds k hk l hl _ (put hw hs)
  obtain ⟨q,e⟩ := lowUnique n (i+j) (k+l) (u+r) (w+s) hn (by omega) (by omega) (by linarith)
  have a := coarse i hi k hk j hj l hl q
  have b : j=l := by omega
  subst k
  subst l
  have := fine i hi j hj u hu w hw r hr s hs e
  omega

#print axioms assemble
#print axioms by_range
#print axioms direct_copies
#print axioms direct_digits

/-! ## The three auxiliary sectors
All index sets are actual finite sets of integers. Using subsets of
the ranges is harmless for directness. Coverage is separate.
-/

def scaled (a : ℤ) (I : Finset ℤ) := I.image fun x => a*x

def rightIndex (τ B b : ℤ) (I K : Finset ℤ) :=
  (I ×ˢ K).image fun p => -(τ*p.1)-(B*τ*b)*p.2

theorem right_coarse {τ B b : ℤ} {I J K : Finset ℤ}
    (ht : 0 < τ) (hB : 0 < B) (hb : 0 < b)
    (hi : ∀ r ∈ I, 0 ≤ r ∧ r < B)
    (labels : ∀ ν ∈ J, ∀ μ ∈ J, ν%τ = μ%τ → ν = μ) :
    Direct (rightIndex τ B b I K) J := by
  intro x hx y hy ν hν μ hμ e
  obtain ⟨⟨r,k⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨s,l⟩,h',rfl⟩ := mem_image.mp hy
  have ar := hi _ (mem_product.mp h).1
  have as' := hi _ (mem_product.mp h').1
  simp only at e ⊢
  have := rightUnique τ B b ν μ r s k l ht hB hb ar.1 ar.2 as'.1 as'.2
    (labels ν hν μ hμ) (by linarith)
  omega

theorem left_coarse {τ z : ℤ} {I J : Finset ℤ}
    (hz : 0 < z) (hi : ∀ i ∈ I, 0 ≤ z*i ∧ z*i < τ)
    (short : ∀ ν ∈ J, ∀ μ ∈ J, -τ < ν-μ → ν-μ < τ → -z < ν-μ ∧ ν-μ < z) :
    Direct (scaled z I) J := by
  intro x hx y hy ν hν μ hμ e
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
  have := leftUnique z τ i j ν μ hz (hi i hi').1 (hi i hi').2 (hi j hj').1 (hi j hj').2
    (short ν hν μ hμ) e
  exact congrArg (fun r => z*r) this.1

lemma scaled_gap {a : ℤ} {I : Finset ℤ} (ha : 0 < a) :
    ∀ i ∈ scaled a I, ∀ j ∈ scaled a I, i < j → a ≤ j-i := by
  intro x hx y hy h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have e : i < j := lt_of_mul_lt_mul_left h ha.le
  have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) ha.le
  linarith

theorem short_coarse {v : ℤ} {B J I : Finset ℤ}
    (hv : 0 ≤ v) (hb : ∀ b ∈ B, 0 ≤ b ∧ b ≤ v)
    (hj : ∀ j ∈ J, 0 ≤ j ∧ j ≤ v) (hd : Direct B J) :
    Direct (add (scaled (2*v+1) I) B) J := by
  apply direct_copies (a:=0) (b:=2*v) hd
  · intro x hx
    obtain ⟨i,hi,j,hj',rfl⟩ := mem_add.mp hx
    have := hb i hi
    have := hj j hj'
    omega
  · intro i hi j hj' h
    have := scaled_gap (show 0 < 2*v+1 by omega) i hi j hj' h
    omega

/-- Conditions shared by the two possible low alphabets. -/
structure Low (n w f : ℤ) (W J : Finset ℤ) (F : ℤ → Finset ℤ) : Prop where
  pos : 0 < n
  slack : w + f < n
  mask : ∀ x ∈ W, 0 ≤ x ∧ x ≤ w
  letters : ∀ j ∈ J, ∀ y ∈ F j, 0 ≤ y ∧ y ≤ f
  plain : ∀ j ∈ J, Direct W (F j)

variable {n w f : ℤ} {W J : Finset ℤ} {F : ℤ → Finset ℤ}

theorem Low.lift (u : Low n w f W J F) {I : Finset ℤ} (coarse : Direct I J) :
    Direct (digits n I (fun _ => W)) (digits n J F) := by
  apply direct_digits (lo:=0) u.pos coarse (fun _ _ => u.plain)
  intro _ _ j hj x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  have := u.mask a ha
  have := u.letters j hj b hb
  have := u.slack
  omega

theorem Low.right (u : Low n w f W J F) (E τ B b : ℤ) (I K : Finset ℤ)
    (ht : 0 < τ) (hB : 0 < B) (hb : 0 < b)
    (hi : ∀ r ∈ I, 0 ≤ r ∧ r < B)
    (labels : ∀ ν ∈ J, ∀ μ ∈ J, ν%τ = μ%τ → ν = μ) :
    Direct ((digits n (rightIndex τ B b I K) (fun _ => rev W 0)).image
      (fun x => E+x)) (digits n J F) := by
  apply direct_translate
  apply direct_digits (lo := -w) u.pos (right_coarse ht hB hb hi labels)
  · intro _ _ j hj a ha c hc r hr s hs e
    have := u.plain j hj _ (mem_rev.mp ha) _ (mem_rev.mp hc) s hs r hr (by omega)
    omega
  · intro _ _ j hj x hx
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_add.mp hx
    have := u.mask _ (mem_rev.mp ha)
    have := u.letters j hj b hb'
    have := u.slack
    omega

theorem Low.short (u : Low n w f W J F) (Y v : ℤ) (B I : Finset ℤ)
    (hv : 0 ≤ v) (hb : ∀ b ∈ B, 0 ≤ b ∧ b ≤ v)
    (hj : ∀ j ∈ J, 0 ≤ j ∧ j ≤ v) (hd : Direct B J) :
    Direct ((digits n (add (scaled (2*v+1) I) B) (fun _ => W)).image
      (fun x => Y+x)) (digits n J F) :=
  direct_translate Y (u.lift (short_coarse hv hb hj hd))

theorem Low.left (u : Low n w f W J F) (τ z step v : ℤ) (I K : Finset ℤ)
    (hz : 0 < z) (hi : ∀ i ∈ I, 0 ≤ z*i ∧ z*i < τ)
    (short : ∀ ν ∈ J, ∀ μ ∈ J, -τ < ν-μ → ν-μ < τ → -z < ν-μ ∧ ν-μ < z)
    (hv : Span (digits n J F) v) (hs : v+n*τ ≤ step) (ht : 0 < τ) :
    Direct (add (scaled step K) (digits n (scaled z I) (fun _ => W))) (digits n J F) := by
  have hn := u.pos
  have hv' := (hv.2.2 v hv.2.1).1
  have hp : 0 < step := by linarith [mul_pos hn ht]
  apply direct_copies (a:=0) (b:=step-1) (u.lift (left_coarse hz hi short))
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨j,hj,c,hc,rfl⟩ := mem_digits.mp ha
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    have := u.mask c hc
    have bounds := hv.2.2 b hb
    have lo := mul_nonneg hn.le (hi i hi').1
    have up := mul_le_mul_of_nonneg_left (show z*i+1 ≤ τ by have := hi i hi'; omega) hn.le
    have fw := u.slack
    obtain ⟨k,hk,e,he,_⟩ := mem_digits.mp hv.1
    have := u.letters k hk e he
    constructor <;> linarith
  · intro x hx y hy e
    have := scaled_gap hp x hx y hy e
    omega

#print axioms left_coarse
#print axioms right_coarse
#print axioms short_coarse
#print axioms Low.left
#print axioms Low.right
#print axioms Low.short

def asInts (S : Finset ℕ) : Finset ℤ := S.image (fun x : ℕ => (x:ℤ))

theorem mask_low {D m : ℕ} {S : Finset ℕ}
    (hw : BudgetMask.Auxiliary D m S)
    (hn : 20*D < m) (hd : 0 < D)
    (hf : ∀ j ∈ J, F j = Filler.F D ∨ F j = Filler.G) :
    Low (m:ℤ) (4*(m:ℤ)/5) (4*(D:ℤ)) (asInts S) J F := by
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := hw.2.1 i hi
    omega
  · intro j hj y hy
    rcases hf j hj with h|h
    · simp [h,Filler.F] at hy
      omega
    · simp [h,Filler.G] at hy
      omega
  · intro j hj a ha b hb c hc e he eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have := BudgetMask.auxiliary_direct hw (hf j hj) hx hy hc he eq
    omega

/-- Lifts actual ordered differences of the mask to distinct starts
in any larger ruler A containing the two chosen fibers. -/
theorem difference_lift {S : Finset ℕ} {A : Finset ℤ} {x y : ℤ} {h : ℕ}
    (a : ∀ i ∈ S, x+i ∈ A) (b : ∀ j ∈ S, y+j ∈ A) :
    LowMask.diffs S (h-(y-x)) ≤ (starts A h).card := by
  refine card_le_card_of_injOn (fun p : ℕ × ℕ => x+p.1) ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_filter,mem_product] at hp
    have e : x+i+(h:ℤ)=y+j := by omega
    exact mem_filter.mpr ⟨a i hp.1.1,e.symm ▸ b j hp.1.2⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq eq
    obtain ⟨_,p⟩ := mem_filter.mp hp
    obtain ⟨_,q⟩ := mem_filter.mp hq
    simp only [Prod.mk.injEq] at p q eq ⊢
    omega

theorem sum_lift {S : Finset ℕ} {A : Finset ℤ} {x y : ℤ} {h t e : ℕ}
    (a : ∀ i ∈ S, x+i ∈ A) (b : ∀ j ∈ S, y-j ∈ A)
    (ht : y-x+e = (h:ℤ)+t) :
    LowMask.sums S e t ≤ (starts A h).card := by
  refine card_le_card_of_injOn (fun p : ℕ × ℕ => x+p.1) ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_filter,mem_product] at hp
    have q : x+i+(h:ℤ)=y-j := by omega
    exact mem_filter.mpr ⟨a i hp.1.1,q.symm ▸ b j hp.1.2⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq eq
    obtain ⟨_,p⟩ := mem_filter.mp hp
    obtain ⟨_,q⟩ := mem_filter.mp hq
    simp only [Prod.mk.injEq] at p q eq ⊢
    omega

def shortIndices (a : ℤ) : Finset ℤ :=
  asInts (range a.toNat) ∪ scaled a (asInts (range (a.toNat+1)))

lemma small_index {x a : ℤ} (lo : 0 ≤ x) (hi : x < a) : x ∈ shortIndices a := by
  exact mem_union_left _ (mem_image.mpr ⟨x.toNat,mem_range.mpr (by omega),by omega⟩)

lemma large_index {x a : ℤ} (lo : 0 ≤ x) (hi : x ≤ a) : a*x ∈ shortIndices a := by
  exact mem_union_right _ (mem_image.mpr ⟨x,mem_image.mpr
    ⟨x.toNat,mem_range.mpr (by omega),by omega⟩,rfl⟩)

def shortGroups (a v : ℤ) (B : Finset ℤ) := add (scaled (2*v+1) (shortIndices a)) B

/-- Coarse representation at each short lag. The two labels, hence
also their low alphabets, are fixed before choosing the mask offsets. -/
theorem short_groups {a v : ℤ} (ha : 0 < a) (hv : Span J v) :
    ∃ B : Finset ℤ, Direct (shortGroups a v B) J ∧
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
  refine ⟨B,short_coarse vp (fun b hb => (mem b).mp (sub hb)) hv.2.2 dir,?_⟩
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

#print axioms mask_low
#print axioms difference_lift
#print axioms sum_lift
#print axioms short_groups
end DirectPair
