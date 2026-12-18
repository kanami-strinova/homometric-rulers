import RankCount
open Finset
noncomputable section
namespace LinearCode
variable {k r : ℕ}
namespace RankGL

lemma bit_ne_eq (b c : Bit) : b ≠ 0 → c ≠ 0 → b = c :=
  (show ∀ a d : Bit, a ≠ 0 → d ≠ 0 → a = d by decide) b c

lemma bit_self (b : Bit) : b + b = 0 := (show ∀ d : Bit, d+d=0 by decide) b

/-- A coordinate projection detects any nonzero vector. -/
lemma detect {x : Vec k r} (hx : x ≠ 0) : ∃ f : Vec k r →+ Bit, f x ≠ 0 := by
  by_contra! h
  apply hx
  exact Prod.ext
    (funext (fun i => h (AddMonoidHom.mk' (fun z : Vec k r => z.1 i) (fun _ _ => rfl))))
    (funext (fun j => h (AddMonoidHom.mk' (fun z : Vec k r => z.2 j) (fun _ _ => rfl))))

/-- Split x from the span of s. This also covers s = 0. -/
lemma one {s x : Vec k r} (hx : x ≠ 0) (hxs : x ≠ s) :
    ∃ f : Vec k r →+ Bit, f s = 0 ∧ f x ≠ 0 := by
  obtain ⟨p,hp⟩ := detect hx
  by_cases ps : p s = 0
  · exact ⟨p,ps,hp⟩
  have ne : x+s ≠ 0 := fun h => hxs (add_right_cancel (h.trans (doubleV s).symm))
  obtain ⟨q,hq⟩ := detect ne
  rw [map_add] at hq
  by_cases qs : q s = 0
  · exact ⟨q,qs,by simpa [qs] using hq⟩
  have qx : q x = 0 := by
    by_contra z
    exact hq ((congrArg (· + q s) (bit_ne_eq _ _ z qs)).trans (bit_self _))
  refine ⟨p+q,?_,?_⟩
  · change p s + q s = 0
    rw [bit_ne_eq _ _ ps qs,bit_self]
  · change p x + q x ≠ 0
    rwa [qx,add_zero]

lemma both {s x y : Vec k r} (hx : x ≠ 0) (hxs : x ≠ s)
    (hy : y ≠ 0) (hys : y ≠ s) :
    ∃ f : Vec k r →+ Bit, f s = 0 ∧ f x ≠ 0 ∧ f y ≠ 0 := by
  obtain ⟨p,ps,px⟩ := one hx hxs
  obtain ⟨q,qs,qy⟩ := one hy hys
  by_cases py : p y = 0
  · by_cases qx : q x = 0
    · exact ⟨p+q,by simp [ps,qs],by simpa [qx] using px,by simpa [py] using qy⟩
    exact ⟨q,qs,qx,qy⟩
  exact ⟨p,ps,px,py⟩

def spread (v : Vec k r) : Bit →+ Vec k r :=
  AddMonoidHom.mk' (fun a => if a = 0 then 0 else v) (by
    intro x y
    by_cases e : x = 0
    · simp [e]
    by_cases d : y = 0
    · simp [d]
    rw [bit_ne_eq _ _ e d,bit_self]
    simp [d,doubleV])

/-- Even over the binary field a single transvection suffices for this
    one-point stabilizer. The identity is allowed when x = y. -/
theorem move {s x y : Vec k r} (hx : x ≠ 0) (hxs : x ≠ s)
    (hy : y ≠ 0) (hys : y ≠ s) :
    ∃ T : Vec k r ≃ Vec k r, (∀ a b, T (a+b) = T a + T b) ∧ T s = s ∧ T x = y := by
  obtain ⟨f,fs,fx,fy⟩ := both hx hxs hy hys
  have t : f (x+y) = 0 := by rw [map_add,bit_ne_eq _ _ fx fy,bit_self]
  let g := spread (x+y)
  have kill (b : Bit) : f (g b) = 0 := by
    change f (if b = 0 then 0 else x+y) = 0
    split <;> simp [t]
  let F := fun z => z + g (f z)
  have inv : Function.Involutive F := by
    intro z
    change z + g (f z) + g (f (z + g (f z))) = z
    rw [map_add,kill,add_zero,add_assoc,doubleV,add_zero]
  refine ⟨⟨F,F,inv,inv⟩,?_,?_,?_⟩
  · intro a b
    change (a+b) + g (f (a+b)) = a + g (f a) + (b + g (f b))
    rw [map_add,map_add]
    ac_rfl
  · change s + g (f s) = s
    rw [fs,map_zero,add_zero]
  · change x + (if f x = 0 then 0 else (x+y)) = y
    rw [if_neg fx,← add_assoc,doubleV,zero_add]

theorem pair {u v w z : Vec k r} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (hw : w ≠ 0) (hz : z ≠ 0) (hneq : w ≠ z) :
    ∃ T : Vec k r ≃ Vec k r, (∀ a b, T (a+b) = T a + T b) ∧
      T 0 = 0 ∧ T u = w ∧ T v = z := by
  obtain ⟨P,lin,zero,p⟩ := move hu hu hw hw
  have nv : P v ≠ 0 := by rw [← zero]; exact P.injective.ne hv
  have nw : P v ≠ w := by rw [← p]; exact P.injective.ne hne.symm
  obtain ⟨Q,lin',fixed,q⟩ := move nv nw hz hneq.symm
  have e : Q 0 = 0 := (AddMonoidHom.mk' Q lin').map_zero
  exact ⟨P.trans Q,fun a b => by simp only [Equiv.trans_apply,lin,lin'],
    by simp [zero,e],by simp [p,fixed],q⟩


/-- A linear map in the custom binary-vector API is determined by
    the values on the unit columns, also in dimension zero. -/
lemma expand (x : X k) : ev unitBit x = x := by
  funext j
  let e : X k →+ Bit := AddMonoidHom.mk' (fun z => z j) (fun _ _ => rfl)
  change e (ev unitBit x) = x j
  rw [ev,map_sum,sum_eq_single j]
  · by_cases h : x j = 0
    · simp [h]
    rw [if_neg h]
    change unitBit j j = x j
    rw [unitBit,if_pos rfl]
    exact bit_ne_eq _ _ (by decide) h
  · intro i _ ne
    by_cases h : x i = 0
    · simp [h]
    rw [if_neg h]
    change unitBit i j = 0
    exact if_neg ne.symm
  · simp

lemma columns {W : Type} [AddCommGroup W] (f : X k →+ W) (x : X k) :
    ev (fun i => f (unitBit i)) x = f x := by
  conv_rhs => rw [← expand x]
  rw [ev,ev,map_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem realize (f : Vec k r → Vec k r) (h : ∀ a b, f (a+b) = f a + f b) :
    ∃ M : Mat k r, ∀ x, act M x = f x := by
  let p : X k →+ Vec k r := AddMonoidHom.mk' (fun a => f (a,0)) (fun a b => by
    simpa using h (a,0) (b,0))
  let q : X r →+ Vec k r := AddMonoidHom.mk' (fun a => f (0,a)) (fun a b => by
    simpa using h (0,a) (0,b))
  refine ⟨(fun i => p (unitBit i),fun j => q (unitBit j)),?_⟩
  rintro ⟨x,y⟩
  change ev (fun i => p (unitBit i)) x + ev (fun j => q (unitBit j)) y = _
  rw [columns,columns]
  change f (x,0) + f (0,y) = f (x,y)
  rw [← h]
  simp

theorem lift_noise (F : Noise k r → Vec k r → Vec k r)
    (add : ∀ b x y, F b (x+y) = F b x + F b y)
    (ker : ∀ b, (univ.filter (fun x => F b x = 0)).card = 2^r)
    (inj : Function.Injective F) :
    ∃ e : Noise k r ≃ Noise k r, ∀ b x, act (e b).val x = F b x := by
  classical
  let M (b) := Classical.choose (realize (F b) (add b))
  have h (b) : act (M b) = F b := funext (Classical.choose_spec (realize (F b) (add b)))
  let p : Noise k r → Noise k r := fun b => ⟨M b,by rw [h]; exact ker b⟩
  have hi : Function.Injective p := by
    intro b c he
    apply inj
    have hbc : M b = M c := congrArg Subtype.val he
    rw [←h b,←h c,hbc]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),fun b => congrFun (h b)⟩

theorem input_perm (T : Vec k r ≃ Vec k r) (lin : ∀ a b, T (a+b) = T a + T b) :
    ∃ e : Noise k r ≃ Noise k r, ∀ b x, act (e b).val x = act b.val (T x) := by
  refine lift_noise (fun b x => act b.val (T x)) (fun b x y => ?_) (fun b => ?_) ?_
  · simp only [lin,additive]
  · refine Eq.trans ?_ b.property
    apply card_bij (fun x _ => T x)
    · intro x hx
      simpa using hx
    · exact fun _ _ _ _ e => T.injective e
    · intro y hy
      obtain ⟨x,rfl⟩ := T.surjective y
      exact ⟨x,by simpa using hy,rfl⟩
  · intro b c h
    apply Subtype.ext
    apply faithful
    funext y
    obtain ⟨x,rfl⟩ := T.surjective y
    exact congrFun h x

theorem output_perm (T : Vec k r ≃ Vec k r) (lin : ∀ a b, T (a+b) = T a + T b) :
    ∃ e : Noise k r ≃ Noise k r, ∀ b x, act (e b).val x = T (act b.val x) := by
  have zero : T 0 = 0 := (AddMonoidHom.mk' T lin).map_zero
  refine lift_noise (fun b x => T (act b.val x)) (fun b x y => ?_) (fun b => ?_) ?_
  · simp only [additive,lin]
  · have h (z : Vec k r) : T z = 0 ↔ z = 0 := by
      rw [← zero, T.injective.eq_iff,zero]
    simpa only [h] using b.property
  · intro b c h
    exact Subtype.ext (faithful (funext (fun x => T.injective (congrFun h x))))

end RankGL

/-- The uniform noise law on binary maps of kernel size 2^r is invariant
    under either pre- or post-composition, with a common linear automorphism
    that transports any ordered pair of distinct nonzero vectors to another. -/
theorem rank_symmetry {u v w z : Vec k r} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (hw : w ≠ 0) (hz : z ≠ 0) (hneq : w ≠ z) :
    ∃ T : Vec k r ≃ Vec k r, T 0 = 0 ∧ T u = w ∧ T v = z ∧
      (∃ e : Noise k r ≃ Noise k r, ∀ b x, act (e b).val x = act b.val (T x)) ∧
      (∃ e : Noise k r ≃ Noise k r, ∀ b x, act (e b).val x = T (act b.val x)) := by
  obtain ⟨T,lin,e,a,b⟩ := RankGL.pair hu hv hne hw hz hneq
  exact ⟨T,e,a,b,RankGL.input_perm T lin,RankGL.output_perm T lin⟩

#print axioms rank_symmetry
#print axioms RankGL.pair
#print axioms RankGL.input_perm
#print axioms RankGL.output_perm
end LinearCode
