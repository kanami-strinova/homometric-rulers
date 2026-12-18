import Nine
import Mathlib.Data.Finset.Prod

open Finset
namespace ThreeLag.Families

abbrev R := Finset ℕ

def Complete (S : R) (D : ℕ) : Prop := ∀ h ≤ D, ∃ x ∈ S, x+h ∈ S

def Iso (S T : R) (h : ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, (∀ i ∈ S, f i ∈ T ∧ g (f i) = i) ∧
    (∀ j ∈ T, g j ∈ S ∧ f (g j) = j) ∧
    ∀ i ∈ S, ∀ j ∈ S, i+h = j ↔ f i + h = f j

lemma reflIso (S : R) (h : ℕ) : Iso S S h :=
  ⟨id,id,fun _ hi => ⟨hi,rfl⟩,fun _ hi => ⟨hi,rfl⟩,fun _ _ _ _ => Iff.rfl⟩

lemma symmIso {S T : R} {h : ℕ} (iso : Iso S T h) : Iso T S h := by
  obtain ⟨f,g,fs,gt,adj⟩ := iso
  refine ⟨g,f,gt,fs,?_⟩
  intro i hi j hj
  have e := adj _ (gt i hi).1 _ (gt j hj).1
  rw [(gt i hi).2,(gt j hj).2] at e
  exact e.symm

def digits : Finset R := {Nine.A,Nine.B}
theorem digit_normal : ∀ S ∈ digits, Normal S 13 := by
  unfold Normal
  decide +kernel

theorem digit_complete : ∀ S ∈ digits, ∀ h ∈ range 14, ∃ i ∈ S, i+h ∈ S := by
  decide +kernel

theorem digit_special : ∀ S ∈ digits, S.card = 9 ∧ 1 ∈ S ∧ 12 ∉ S := by
  decide +kernel

set_option maxHeartbeats 2200000 in
theorem directed : ∀ h ∈ range 14, h ≠ 0 → ∀ i ∈ Nine.A, ∀ j ∈ Nine.A,
    i+h = j ↔ Nine.p h i + h = Nine.p h j := by
  decide +kernel

lemma zero_iso : Iso Nine.A Nine.B 0 := by
  obtain ⟨f,g,fa,gb,_⟩ : Iso Nine.A Nine.B 1 :=
    ⟨Nine.p 1,Nine.r 1,(Nine.all_tests 1 (by decide) (by decide)).1,
      (Nine.all_tests 1 (by decide) (by decide)).2.1,directed 1 (by decide) (by decide)⟩
  refine ⟨f,g,fa,gb,?_⟩
  intro i hi j hj
  simp only [add_zero]
  refine ⟨congrArg _,fun e => ?_⟩
  have he := congrArg g e
  rwa [(fa i hi).2,(fa j hj).2] at he

theorem digit_iso {S T : R} (s : S ∈ digits) (t : T ∈ digits) (h : ℕ) (hh : h ≤ 13) :
    Iso S T h := by
  have ab : Iso Nine.A Nine.B h := by
    by_cases e : h = 0
    · rw [e]; exact zero_iso
    have m := mem_range.mpr (show h < 14 by omega)
    exact ⟨Nine.p h,Nine.r h,(Nine.all_tests h m e).1,
      (Nine.all_tests h m e).2.1,directed h m e⟩
  simp only [digits,mem_insert,mem_singleton] at s t
  rcases s with rfl|rfl <;> rcases t with rfl|rfl <;>
    first | exact reflIso _ _ | exact ab | exact symmIso ab

def join (S U : R) : R := (S ×ˢ U).image fun z => z.1 + 27*z.2
def D : ℕ → ℕ
  | 0 => 0
  | n+1 => 13 + 27*D n
def family : ℕ → Finset R
  | 0 => {{0}}
  | n+1 => (digits ×ˢ family n).image fun z => join z.1 z.2

variable {S T U V : R} {n d : ℕ}

lemma join_mem {i j : ℕ} (hi : i ∈ S) (hj : j ∈ U) : i + 27*j ∈ join S U :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

lemma join_dest {k : ℕ} (hk : k ∈ join S U) : ∃ i ∈ S, ∃ j ∈ U, i + 27*j = k := by
  obtain ⟨⟨i,j⟩,m,e⟩ := mem_image.mp hk
  exact ⟨i,(mem_product.mp m).1,j,(mem_product.mp m).2,e⟩

lemma family_dest (h : S ∈ family (n+1)) : ∃ i ∈ digits, ∃ j ∈ family n, join i j = S := by
  rw [family] at h
  obtain ⟨⟨i,j⟩,m,e⟩ := mem_image.mp h
  exact ⟨i,(mem_product.mp m).1,j,(mem_product.mp m).2,e⟩

lemma digit_split {h : ℕ} (hh : h ≤ 13+27*d) :
    ∃ u v q : ℕ, u ≤ 13 ∧ v ≤ 13 ∧ (u=0 ∨ v=0) ∧ q ≤ d ∧ h+v=u+27*q := by
  by_cases e : h%27 ≤ 13
  · exact ⟨h%27,0,h/27,e,by omega,Or.inr rfl,by omega,by omega⟩
  · exact ⟨0,27-h%27,h/27+1,by omega,by omega,Or.inl rfl,by omega,by omega⟩

lemma normal (hs : S ∈ family n) : Normal S (D n) := by
  induction n generalizing S with
  | zero =>
    simp only [family,mem_singleton] at hs
    subst S
    simp [Normal,D]
  | succ n ih =>
    obtain ⟨X,hx,Y,hy,rfl⟩ := family_dest hs
    have a := digit_normal X hx
    have b := ih hy
    rw [D]
    refine ⟨by simpa using join_mem a.1 b.1, join_mem a.2.1 b.2.1, ?_⟩
    intro i hi
    obtain ⟨x,m,y,l,rfl⟩ := join_dest hi
    have := a.2.2 x m
    have := b.2.2 y l
    omega

theorem complete (hs : S ∈ family n) : Complete S (D n) := by
  induction n generalizing S with
  | zero =>
    simp only [family,mem_singleton] at hs
    subst S
    simp [Complete,D]
  | succ n ih =>
    obtain ⟨X,hx,Y,hy,rfl⟩ := family_dest hs
    intro h hh
    rw [D] at hh
    obtain ⟨u,v,q,hu,hv,e,hq,eq⟩ := digit_split hh
    obtain ⟨j,hj,hj'⟩ := ih hy q hq
    rcases e with e|e
    · obtain ⟨i,hi,hi'⟩ := digit_complete X hx v (mem_range.mpr (by omega))
      refine ⟨i+v+27*j,join_mem hi' hj,?_⟩
      rw [show i+v+27*j+h=i+27*(j+q) by omega]
      exact join_mem hi hj'
    · obtain ⟨i,hi,hi'⟩ := digit_complete X hx u (mem_range.mpr (by omega))
      refine ⟨i+27*j,join_mem hi hj,?_⟩
      rw [show i+27*j+h=i+u+27*(j+q) by omega]
      exact join_mem hi' hj'

lemma join_card (hx : S ∈ digits) : (join S U).card = S.card*U.card := by
  unfold join
  rw [card_image_of_injOn,card_product]
  rintro ⟨i,j⟩ m ⟨k,l⟩ m' eq
  have a := (digit_normal _ hx).2.2 i (mem_product.mp m).1
  have b := (digit_normal _ hx).2.2 k (mem_product.mp m').1
  simp only [Prod.mk.injEq] at *
  omega

theorem size (hs : S ∈ family n) : S.card = 9^n := by
  induction n generalizing S with
  | zero =>
    simp only [family,mem_singleton] at hs
    simp [hs]
  | succ n ih =>
    obtain ⟨X,hx,Y,hy,rfl⟩ := family_dest hs
    rw [join_card hx,(digit_special X hx).1,ih hy,pow_succ,mul_comm]

theorem diameter (n : ℕ) : D n = (27^n - 1)/2 := by
  suffices 2 * D n + 1 = 27^n by omega
  induction n with
  | zero => rfl
  | succ n ih => rw [D,pow_succ,← ih]; ring

lemma join_inclusion (hs : S ∈ digits) (ht : T ∈ digits) (hu : U ∈ family n)
    (e : join S U = join T V) : S ⊆ T ∧ U ⊆ V := by
  constructor
  · intro i hi
    have m := join_mem hi (normal hu).1
    rw [e] at m
    obtain ⟨k,mk,l,_,eq⟩ := join_dest m
    have a := (digit_normal _ hs).2.2 i hi
    have b := (digit_normal _ ht).2.2 k mk
    rwa [show i=k by omega]
  · intro j hj
    have m := join_mem (digit_normal _ hs).1 hj
    rw [e] at m
    obtain ⟨k,mk,l,ml,eq⟩ := join_dest m
    have b := (digit_normal _ ht).2.2 k mk
    rwa [show j=l by omega]

theorem number (n : ℕ) : (family n).card = 2^n := by
  induction n with
  | zero => simp [family]
  | succ n ih =>
    rw [family,card_image_of_injOn,card_product,ih,show digits.card = 2 by decide +kernel,
      pow_succ,mul_comm]
    rintro ⟨X,Y⟩ m ⟨X',Y'⟩ m' eq
    change (X,Y) ∈ digits ×ˢ family n at m
    change (X',Y') ∈ digits ×ˢ family n at m'
    change join X Y = join X' Y' at eq
    obtain ⟨hx,hy⟩ := mem_product.mp m
    obtain ⟨hx',hy'⟩ := mem_product.mp m'
    obtain ⟨e,f⟩ := join_inclusion hx hx' hy eq
    obtain ⟨e',f'⟩ := join_inclusion hx' hx hy' eq.symm
    exact Prod.ext (Subset.antisymm e e') (Subset.antisymm f f')

lemma special (hs : S ∈ family (n+1)) : 1 ∈ S ∧ D (n+1) - 1 ∉ S := by
  obtain ⟨X,hx,Y,hy,rfl⟩ := family_dest hs
  have s := digit_special _ hx
  refine ⟨by simpa using join_mem s.2.1 (normal hy).1,?_⟩
  intro m
  obtain ⟨i,hi,j,_,eq⟩ := join_dest m
  have := (digit_normal _ hx).2.2 i hi
  rw [D] at eq
  exact s.2.2 (by rwa [← show i = 12 by omega])

theorem distinct (hs : S ∈ family n) (ht : T ∈ family n) (e : S ≠ T) :
    ¬ Congruent S T (D n) := by
  rintro (same|rev)
  · apply e
    ext i
    by_cases hi : i ≤ D n
    · specialize same i hi
      unfold mark at same
      split_ifs at same <;> first | omega | simp_all
    · exact iff_of_false (fun h => hi ((normal hs).2.2 i h))
        (fun h => hi ((normal ht).2.2 i h))
  · cases n with
    | zero => simp only [family,mem_singleton] at hs ht; exact e (hs.trans ht.symm)
    | succ n =>
      specialize rev 1 (by rw [D]; omega)
      simp [mark,(special hs).1,(special ht).2] at rev

/-- Lift two maps by taking the low digit and the tail separately. -/
def liftMap (f g : ℕ → ℕ) (x : ℕ) : ℕ := f (x % 27) + 27*g (x/27)

lemma lift_eval (f g : ℕ → ℕ) (i j : ℕ) (hi : i ≤ 13) :
    liftMap f g (i+27*j) = f i + 27*g j := by
  unfold liftMap
  rw [show (i+27*j)%27 = i by omega,show (i+27*j)/27 = j by omega]

lemma packed {f g p q : ℕ → ℕ} (hs : S ∈ digits) (ht : T ∈ digits)
    (m : ∀ i ∈ S, f i ∈ T ∧ p (f i) = i) (l : ∀ j ∈ U, g j ∈ V ∧ q (g j) = j) :
    ∀ x ∈ join S U, liftMap f g x ∈ join T V ∧ liftMap p q (liftMap f g x) = x := by
  intro x hx
  obtain ⟨i,hi,j,hj,rfl⟩ := join_dest hx
  rw [lift_eval f g i j ((digit_normal _ hs).2.2 i hi)]
  refine ⟨join_mem (m i hi).1 (l j hj).1,?_⟩
  rw [lift_eval p q (f i) (g j) ((digit_normal _ ht).2.2 _ (m i hi).1),(m i hi).2,(l j hj).2]

lemma eq_digits {i j k l h u v q : ℕ} (hi : i ≤ 13) (hk : k ≤ 13)
    (hu : u ≤ 13) (hv : v ≤ 13) (eq : h+v=u+27*q) :
    i+27*j+h = k+27*l ↔ i+u=k+v ∧ j+q=l := by omega

theorem graphs (hs : S ∈ family n) (ht : T ∈ family n) (h : ℕ) (hh : h ≤ D n) :
    Iso S T h := by
  induction n generalizing S T h with
  | zero =>
    simp only [family,mem_singleton] at hs ht
    subst S T
    exact reflIso _ _
  | succ n ih =>
    obtain ⟨X,hx,Y,hy,rfl⟩ := family_dest hs
    obtain ⟨Z,hz,W,hw,rfl⟩ := family_dest ht
    rw [D] at hh
    obtain ⟨u,v,q,hu,hv,e,hq,eq⟩ := digit_split hh
    obtain ⟨f,p,fx,pz,ef⟩ := digit_iso hx hz (u+v) (by omega)
    obtain ⟨g,r,gy,rw',eg⟩ := ih hy hw q hq
    refine ⟨liftMap f g,liftMap p r,packed hx hz fx gy,packed hz hx pz rw',?_⟩
    intro a ha b hb
    obtain ⟨i,hi,j,hj,rfl⟩ := join_dest ha
    obtain ⟨k,hk,l,hl,rfl⟩ := join_dest hb
    have bi := (digit_normal _ hx).2.2 i hi
    have bk := (digit_normal _ hx).2.2 k hk
    have ci := (digit_normal _ hz).2.2 _ (fx i hi).1
    have ck := (digit_normal _ hz).2.2 _ (fx k hk).1
    rw [lift_eval f g i j bi,lift_eval f g k l bk,
        eq_digits bi bk hu hv eq,eq_digits ci ck hu hv eq,eg j hj l hl]
    have e1 := ef i hi k hk
    have e2 := ef k hk i hi
    omega

theorem undirected (hs : S ∈ family n) (ht : T ∈ family n) (h : ℕ) (hh : h ≤ D n) :
    ∃ f g : ℕ → ℕ, (∀ i ∈ S, f i ∈ T ∧ g (f i) = i) ∧
      (∀ j ∈ T, g j ∈ S ∧ f (g j) = j) ∧
      ∀ i ∈ S, ∀ j ∈ S, Nine.Edge h i j ↔ Nine.Edge h (f i) (f j) := by
  obtain ⟨f,g,fs,gt,e⟩ := graphs hs ht h hh
  refine ⟨f,g,fs,gt,?_⟩
  intro i hi j hj
  unfold Nine.Edge
  rw [e i hi j hj,e j hj i hi]

#print axioms number
#print axioms diameter
#print axioms complete
#print axioms size
#print axioms distinct
#print axioms graphs
#print axioms undirected
end ThreeLag.Families

