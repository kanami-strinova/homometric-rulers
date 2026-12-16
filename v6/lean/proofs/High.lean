import Digits
import BudgetMask
import Equal

/- Fixed MA(1) high template. z = 12, L = 60 n, H = 1260.
All high digits are measured in units of L; a free multiple of H
absorbs shifts by the period, including the outer block lift. -/
open Finset Filler Digits
namespace High

def label : Finset ℤ := {1,2,5,15,17}
def high (r e x y J : ℤ) : Prop :=
  x ∈ label ∧ y ∈ label ∧ 0 ≤ J ∧ J < 60 ∧
  ∃ k : ℤ, x-y-21*J = r-e+1260*k

lemma cover (q : ℤ) : ∃ x ∈ label, ∃ y ∈ label, (x-y)%21 = q%21 := by
  have a : q%21=0 ∨ q%21=1 ∨ q%21=2 ∨ q%21=3 ∨ q%21=4 ∨ q%21=5 ∨ q%21=6 ∨ q%21=7 ∨ q%21=8 ∨ q%21=9 ∨ q%21=10 ∨ q%21=11 ∨ q%21=12 ∨ q%21=13 ∨ q%21=14 ∨ q%21=15 ∨ q%21=16 ∨ q%21=17 ∨ q%21=18 ∨ q%21=19 ∨ q%21=20 := by
    omega
  rcases a with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
  · exact ⟨1,by simp [label],1,by simp [label],by omega⟩
  · exact ⟨2,by simp [label],1,by simp [label],by omega⟩
  · exact ⟨17,by simp [label],15,by simp [label],by omega⟩
  · exact ⟨5,by simp [label],2,by simp [label],by omega⟩
  · exact ⟨5,by simp [label],1,by simp [label],by omega⟩
  · exact ⟨1,by simp [label],17,by simp [label],by omega⟩
  · exact ⟨2,by simp [label],17,by simp [label],by omega⟩
  · exact ⟨1,by simp [label],15,by simp [label],by omega⟩
  · exact ⟨2,by simp [label],15,by simp [label],by omega⟩
  · exact ⟨5,by simp [label],17,by simp [label],by omega⟩
  · exact ⟨15,by simp [label],5,by simp [label],by omega⟩
  · exact ⟨5,by simp [label],15,by simp [label],by omega⟩
  · exact ⟨17,by simp [label],5,by simp [label],by omega⟩
  · exact ⟨15,by simp [label],2,by simp [label],by omega⟩
  · exact ⟨15,by simp [label],1,by simp [label],by omega⟩
  · exact ⟨17,by simp [label],2,by simp [label],by omega⟩
  · exact ⟨17,by simp [label],1,by simp [label],by omega⟩
  · exact ⟨1,by simp [label],5,by simp [label],by omega⟩
  · exact ⟨2,by simp [label],5,by simp [label],by omega⟩
  · exact ⟨15,by simp [label],17,by simp [label],by omega⟩
  · exact ⟨1,by simp [label],2,by simp [label],by omega⟩

theorem solvable (r e : ℤ) : ∃ x y J, high r e x y J := by
  obtain ⟨x,hx,y,hy,eq⟩ := cover (r-e)
  let t := (x-y-(r-e))/21
  have ht : x-y-(r-e) = 21*t := by unfold t; omega
  exact ⟨x,y,t%60,hx,hy,by omega,by omega,t/60,by omega⟩

theorem unique48 {x y J : ℤ} :
    high 48 0 x y J ↔ x=2 ∧ y=17 ∧ J=57 := by
  constructor
  · rintro ⟨a,b,hj,hj',k,hk⟩
    simp only [label,mem_insert,mem_singleton] at a b
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by simp [label],by simp [label],by norm_num,by norm_num,-1,by norm_num⟩

/-- Equivalence with the actual high bases. The index of x in the second
group need not be known for the residue test. -/
def first (J : ℤ) : ℤ := (21+6*1260)*J
def second (x u : ℤ) : ℤ := x+6*1260*(60+u)

theorem high_lift {r e x y J : ℤ} (h : high r e x y J) (u : ℤ) :
    ∃ k : ℤ, second x u-y-first J = r-e+1260*k := by
  obtain ⟨_,_,_,_,k,hk⟩ := h
  exact ⟨k+6*(60+u)-6*J,by unfold second first;omega⟩

#print axioms solvable
#print axioms unique48
#print axioms high_lift

/-- Exact equality of the target and observed differences modulo T.
The low part is not reduced modulo the digit period. -/
def Matches (N a low top : ℤ) : Prop :=
  ∃ k : ℤ, low+60*N*top = a+60*N*48+75600*N*k

lemma split_match {N a low top : ℤ} (h : Matches N a low top) :
    ∃ e k : ℤ, low=a+60*N*e ∧ top=48-e+1260*k := by
  obtain ⟨k,h⟩ := h
  exact ⟨48+1260*k-top,k,by linarith only [h],by omega⟩

lemma carry {N a low top : ℤ} (h : Matches N a low top)
    (hn : 0 < N) (ha : 2*N ≤ a) (ha' : a < 3*N)
    (l : -12*N ≤ low) (u : low ≤ 60*N) :
    ∃ e k : ℤ, (e = -1 ∨ e=0) ∧ top=48-e+1260*k := by
  obtain ⟨e,k,h₁,h₂⟩ := split_match h
  refine ⟨e,k,?_,h₂⟩
  by_contra he
  rcases (show e ≤ -2 ∨ 1 ≤ e by omega) with ee|ee <;>
    have t := mul_le_mul_of_nonneg_left ee hn.le <;> linarith

variable {N a d y x w i j J j' : ℤ}

/-- d is the true difference of the bottom offsets (including f or g).
This treats arbitrary integer shifts by the full period. -/
theorem exclude11 (hn : 0 < N) (ha : 2*N ≤ a) (ha' : a < 3*N)
    (dl : -N < d) (du : d < N) (i J J' y : ℤ) :
    ¬ Matches N a (d+N*(12*i)) (first J'-y-first J) := by
  intro h
  obtain ⟨e,k,he,_⟩ := split_match h
  rcases le_or_gt (i-5*e) 0 with t|t
  · have := mul_le_mul_of_nonneg_left t hn.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ i-5*e by omega) hn.le
    linarith

theorem exclude21 (hn : 0 < N) (ha : 2*N ≤ a) (ha' : a < 3*N)
    (dl : -N < d) (du : d < N) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < 12) (hy : y ∈ label) (hw : w ∈ label) (J u : ℤ) :
    ¬ Matches N a (d+N*(12*i-j)) (first J-y-second w u) := by
  intro h
  have l := mul_le_mul_of_nonneg_left (show -11 ≤ 12*i-j by omega) hn.le
  have r := mul_le_mul_of_nonneg_left (show 12*i-j ≤ 48 by omega) hn.le
  obtain ⟨e,k,he,eq⟩ := carry h hn ha ha' (by linarith) (by linarith)
  simp only [label,mem_insert,mem_singleton] at hy hw
  unfold first second at eq
  omega

lemma label_bounds (hx : x ∈ label) : 1 ≤ x ∧ x ≤ 17 := by
  simp only [label,mem_insert,mem_singleton] at hx
  omega

theorem exclude22 (hn : 0 < N) (ha : 2*N ≤ a) (ha' : a < 3*N)
    (dl : -N < d) (du : d < N) (hi : 0 ≤ i) (hi' : i < 5)
    (hj : 0 ≤ j) (hj' : j < 12) (hk : 0 ≤ j') (hk' : j' < 12)
    (hy : y ∈ label) (hw : w ∈ label) (hx : x ∈ label) (u v : ℤ) :
    ¬ Matches N a (d+N*(12*i+j'-j)) (second x v-y-second w u) := by
  intro h
  have l := mul_le_mul_of_nonneg_left (show -11 ≤ 12*i+j'-j by omega) hn.le
  have r := mul_le_mul_of_nonneg_left (show 12*i+j'-j ≤ 59 by omega) hn.le
  obtain ⟨e,k,he,eq⟩ := carry h hn ha ha' (by linarith) (by linarith)
  have := label_bounds hy
  have := label_bounds hx
  have := label_bounds hw
  unfold second at eq
  omega

#print axioms exclude11
#print axioms exclude21
#print axioms exclude22

variable {M D K : ℕ} {R S : Finset (Coord D)}

lemma offset_range (H : Good M D R S)
    {q f : ℤ} (hq : Rfull M K R q ∨ Sfull M K S q)
    (hf : f ∈ F D ∨ f ∈ G) : 0 ≤ q+f ∧ q+f < n D K := by
  have hd := H.eq
  have hp : 0 < p D := by unfold p; omega
  have off : 0 ≤ f ∧ f ≤ 4*(D:ℤ) := by
    rcases hf with hf|hf
    · exact offset_bound hf
    simp only [G,mem_insert,mem_singleton] at hf
    omega
  have q' : ∃ b u : ℤ, 0 ≤ b ∧ b < 90*(D:ℤ) ∧ 0 ≤ u ∧ u < K ∧ q=b+p D*u := by
    rcases hq with ⟨b,u,hb,lu,ru,rfl⟩|⟨b,u,hb,lu,ru,rfl⟩
    · refine ⟨b,u,?_,?_,lu,ru,rfl⟩ <;>
        rcases hb with ⟨⟨_,_,_⟩,_⟩|h <;>
        first | omega | have := filler_spin H.left h; omega
    · refine ⟨b,u,?_,?_,lu,ru,rfl⟩ <;>
        rcases hb with ⟨_,_,_⟩|h <;>
        first | omega | have := filler_spin H.right h; omega
  obtain ⟨b,u,hb,hb',lu,ru,rfl⟩ := q'
  have l := mul_nonneg hp.le lu
  have r := mul_le_mul_of_nonneg_left (show u+1 ≤ (K:ℤ) by omega) hp.le
  have b' : b+f < p D := by unfold p; omega
  unfold n
  constructor <;> linarith

theorem difference_range (H : Good M D R S)
    {b s f g : ℤ} (hb : Rfull M K R b) (hs : Sfull M K S s)
    (hf : f ∈ F D ∨ f ∈ G) (hg : g ∈ F D ∨ g ∈ G) :
    -n D K < s+g-b-f ∧ s+g-b-f < n D K := by
  have := offset_range H (Or.inl hb) hf
  have := offset_range H (Or.inr hs) hg
  omega

theorem selected_digit (H : Good M D R S)
    (ha : 2*n D K ≤ a) (ha' : a < 3*n D K) (hp : p D ∣ a) :
    ∃ t : ℤ, 0 ≤ t ∧ t < K ∧ a = rare D K t 12 0 2 := by
  obtain ⟨v,rfl⟩ := hp
  have h : 0 < p D := by have := H.eq; unfold p; omega
  unfold n at ha ha'
  have l : 2*(K:ℤ) ≤ v := by apply le_of_mul_le_mul_left _ h; linarith
  have u : v < 3*(K:ℤ) := by apply lt_of_mul_lt_mul_left _ h.le; linarith
  exact ⟨v-2*K,by omega,by omega,by unfold rare n;ring⟩

/-- Every match at a selected residue, in the remaining orientation,
uses the same high labels and the exact special low solution. -/
theorem recover12 (H : Good M D R S)
    (ha : 2*n D K ≤ a) (ha' : a < 3*n D K) (hp : p D ∣ a)
    {s b f g u : ℤ} (hb : Rfull M K R b) (hs : Sfull M K S s)
    (hf : f ∈ F D) (hg : g ∈ G)
    (hi : 0 ≤ i) (hi' : i < 5) (hj : 0 ≤ j) (hj' : j < 12)
    (hx : x ∈ label) (hy : y ∈ label) (hJ : 0 ≤ J) (hJ' : J < 60)
    (hm : Matches (n D K) a (s+g-b-f+n D K*(12*i+j)) (second x u-y-first J)) :
    x=2 ∧ y=17 ∧ J=57 ∧ i=0 ∧ j=2 ∧
    ∃ t ∈ X M, b=t+green t ∧ f=gold D t ∧ g=green t ∧ s=a-2*n D K+t+f := by
  obtain ⟨v,hv,hv',rfl⟩ := selected_digit H ha ha' hp
  obtain ⟨e,k,h₁,h₂⟩ := split_match hm
  have hw : valid M K R S 12 (rare D K v 12 0 2) ⟨b,s,f,g,i,j,e⟩ := by
    refine ⟨hb,hs,hf,hg,hi,hi',hj,hj',?_⟩
    dsimp
    linarith only [h₁]
  obtain ⟨t,ht,he⟩ := only_code H hv hv' (by norm_num : (0:ℤ) ≤ 0) (by norm_num)
    (by norm_num : (0:ℤ) ≤ 2) (by norm_num) hw
  simp only [code,Solution.mk.injEq] at he
  have high' : high 48 0 x y J := by
    refine ⟨hx,hy,hJ,hJ',k-6*(60+u)+6*J,?_⟩
    unfold second first at h₂
    omega
  obtain ⟨a₁,a₂,a₃⟩ := unique48.mp high'
  refine ⟨a₁,a₂,a₃,by omega,by omega,t,ht,by omega,by omega,by omega,?_⟩
  unfold rare
  rw [mul_zero]
  omega

#print axioms difference_range
#print axioms selected_digit
#print axioms recover12

/-- Distinct low starts indexed by a successful rotation and a red copy.
The offset f is fixed for a non-rare target. -/
def copies (K : ℕ) (R S : Finset (Coord D)) (q : Coord D) : Finset ℤ :=
  (hits R S q ×ˢ (univ : Finset (Fin K))).image
    fun t => Filler.val t.1 + p D*t.2.val

theorem copy_card {q : Coord D} (hd : 0 < D) (hc : Many R S q) (K : ℕ) :
    100*D*K ≤ 4*Mask.cost 20 2 2 * (copies K R S q).card := by
  have hp : 0 < p D := by unfold p; omega
  rw [copies,card_image_of_injOn,card_product,card_univ,Fintype.card_fin]
  · unfold Many at hc
    have h : 100*D ≤ 4*Mask.cost 20 2 2 * (hits R S q).card := by linarith only [hc]
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right K h
  rintro ⟨x,l⟩ _ ⟨y,m⟩ _ e
  simp only at e
  have u := PlacementV4.lowUnique (p D) l.val m.val (Filler.val x) (Filler.val y) hp
    (by unfold p Filler.val; omega) (by unfold p Filler.val;omega) (by omega)
  unfold Filler.val at u
  exact Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))

theorem copy_valid {f g b : ℤ} {q : Coord D} (hf : f ∈ F D) (hg : g ∈ G)
    (ha : Congr D (a+f-g) (Filler.val q)) (hb : b ∈ copies K R S q) :
    ∃ w, valid M K R S 12 a w ∧ w.b=b ∧ w.f=f ∧ w.g=g := by
  obtain ⟨⟨x,l⟩,h,rfl⟩ := mem_image.mp hb
  have hit := (mem_product.mp h).1
  obtain ⟨v,t,hv⟩ := copy_lift hit ha l
  obtain ⟨hr,hs,_⟩ := hits_sound hit
  let i := ((-t)%60)/12
  let j := ((-t)%60)%12
  let e := -((-t)/60)
  have i₁ : 0 ≤ i := by unfold i;omega
  have i₂ : i < 5 := by unfold i;omega
  have j₁ : 0 ≤ j := by unfold j;omega
  have j₂ : j < 12 := by unfold j;omega
  have comb : t+12*i+j = 60*e := by unfold i j e;omega
  let s := Filler.val (rot q x)+p D*v.val
  refine ⟨⟨Filler.val x+p D*l.val,s,f,g,i,j,e⟩,?_,rfl,rfl,rfl⟩
  refine ⟨⟨Filler.val x,l.val,Or.inr ⟨x,hr,rfl⟩,by omega,by omega,rfl⟩,
    ⟨Filler.val (rot q x),v.val,Or.inr ⟨_,hs,rfl⟩,by omega,by omega,rfl⟩,
    hf,hg,i₁,i₂,j₁,j₂,?_⟩
  dsimp only
  unfold s n p
  have t' := congrArg (fun y : ℤ => y*(100*(D:ℤ)*K)) comb
  dsimp only at t'
  linarith only [hv,t']

/-- For any nonrare target choose one common offset and a linear number
of distinct red low digits, each extendable to both residue equations. -/
theorem nonrare (M K : ℕ) (hd : 0 < D) (hc : BudgetMask.Colours D R S)
    (ha : ¬p D ∣ a) (r : ℤ) :
    ∃ f ∈ F D, ∃ g ∈ G, ∃ starts : Finset ℤ,
      100*D*K ≤ 4*Mask.cost 20 2 2 * starts.card ∧
      ∀ b ∈ starts, ∃ w, valid M K R S 12 a w ∧ w.b=b ∧ w.f=f ∧ w.g=g ∧
        ∃ x y J, high r w.e x y J := by
  have hp : 0 < p D := by unfold p;omega
  have u₁ := Int.emod_nonneg a (ne_of_gt hp)
  have u₂ := Int.emod_lt_of_pos a hp
  let u : Coord D := ⟨(a%p D).toNat,by unfold p at *;omega⟩
  have uv : Filler.val u = a%p D := Int.toNat_of_nonneg u₁
  have nz : u.val ≠ 0 := by
    intro h
    have e : a%p D=0 := by unfold Filler.val at uv;omega
    exact ha (Int.dvd_of_emod_eq_zero e)
  obtain ⟨f,hf,g,hg,q,hq,m⟩ := hc.2.2.2.2.2.2 u nz
  have cc : Congr D (a+f-g) (Filler.val q) := by
    refine ⟨a/(p D),?_⟩
    rw [hq,uv]
    have e := Int.emod_def a (p D)
    unfold p at e ⊢
    linarith only [e]
  refine ⟨f,hf,g,hg,copies K R S q,copy_card hd m K,?_⟩
  intro b hb
  obtain ⟨w,hw,e₁,e₂,e₃⟩ := copy_valid (M:=M) hf hg cc hb
  exact ⟨w,hw,e₁,e₂,e₃,solvable r w.e⟩

#print axioms copy_card
#print axioms copy_valid
#print axioms nonrare

/-- It suffices for the outer lift to preserve the low start up to a
common translation and arbitrary shifts by n. This gives actual lag
multiplicity in the observed ruler, even when block shifts differ. -/
theorem nonrare_count (H : Good M D R S) (hc : BudgetMask.Colours D R S)
    (K : ℕ) (ha : ¬p D ∣ a) (r c : ℤ) (A : Finset ℤ) (h : ℕ)
    (lift' : ∀ w, valid M K R S 12 a w → ∀ x y J, high r w.e x y J →
      ∃ k : ℤ, c+n D K*k+(w.b+w.f) ∈ Joint.Runs.starts A h) :
    100*D*K ≤ 4*Mask.cost 20 2 2 * (Joint.Runs.starts A h).card := by
  have hd : 0 < D := by have := H.eq; omega
  obtain ⟨f,hf,g,_,T,hm,hT⟩ := nonrare M K hd hc ha r
  have choices : ∀ b : ℤ, ∃ k : ℤ, b ∈ T →
      c+n D K*k+(b+f) ∈ Joint.Runs.starts A h := by
    intro b
    by_cases hb : b ∈ T
    · obtain ⟨w,hw,hb',hf',_,x,y,J,hu⟩ := hT b hb
      obtain ⟨k,hk⟩ := lift' w hw x y J hu
      rw [hb',hf'] at hk
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun t => (hb t).elim⟩
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice choices
  have bounds (b : ℤ) (hb : b ∈ T) : 0 ≤ b+f ∧ b+f < n D K := by
    obtain ⟨w,hw,hb',_⟩ := hT b hb
    rw [← hb']
    exact offset_range H (Or.inl hw.1) (Or.inl hf)
  apply hm.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun b => c+n D K*k b+(b+f)) (fun b hb => hk b hb)
  intro b hb b' hb' e
  dsimp at e
  have a₁ := bounds b hb
  have a₂ := bounds b' hb'
  have u := PlacementV4.lowUnique (n D K) (k b) (k b') (b+f) (b'+f)
    (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms nonrare_count
end High
