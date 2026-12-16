import Assembly
import High

open Finset DirectPair Digits
noncomputable section
namespace Lower

variable {U V : Finset ℤ} {M D : ℕ} {R S : Finset (Filler.Coord D)} {h : ℕ}

/-- Main template at z=12. Only the inclusion of the four groups and the
    template width are required. The two origins g.left and g.right
    are the actual outer progressions. -/
structure Main (U V : Finset ℤ) (M D : ℕ) (R S : Finset (Filler.Coord D)) (h : ℕ) where
  g : Lift.Grid h
  period : g.T = 75600*n D (M^4)
  width : 60*n D (M^4)*483858 ≤ g.w
  groups : ∀ x ∈ High.label, ∀ y ∈ High.label, ∀ J : ℤ, 0 ≤ J → J < 60 →
    ∃ u : ℤ, 0 ≤ u ∧ u ≤ 4 ∧
      Lift.Groups U V M D (M^4) R S g (60*n D (M^4)*y)
        (60*n D (M^4)*High.first J) (60*n D (M^4)*High.second x u) 12

lemma rem (u k : ℤ) : u%k + k*(u/k) = u := by rw [Int.emod_def];ring

lemma wide {N w x y J u b s : ℤ} (hn : 0 < N) (ww : 60*N*483858 ≤ w)
    (hx : x ∈ High.label) (hy : y ∈ High.label)
    (j1 : 0 ≤ J) (j2 : J < 60) (u1 : 0 ≤ u) (u2 : u ≤ 4)
    (a : 0 ≤ b) (b' : b < N) (c : 0 ≤ s) (e : s < 60*N) :
    let diff := 60*N*High.second x u+s-(60*N*y+60*N*High.first J+b);
    -w ≤ diff ∧ diff ≤ w := by
  have xx := High.label_bounds hx
  have yy := High.label_bounds hy
  have hi : 0 ≤ High.second x u ∧ High.second x u ≤ 483857 := by unfold High.second;omega
  have lo : 0 ≤ y + High.first J ∧ y + High.first J ≤ 483857 := by unfold High.first;omega
  have t := mul_nonneg hn.le hi.1
  have t' := mul_le_mul_of_nonneg_left hi.2 hn.le
  have k := mul_nonneg hn.le lo.1
  have k' := mul_le_mul_of_nonneg_left lo.2 hn.le
  dsimp
  constructor <;> linarith

lemma full_height (G : Good M D R S) : 0 < n D (M^4) := by
  have m := G.big
  have dp : (0:ℤ) < D := by have := G.eq;omega
  have mp : 0 < M := by omega
  unfold n p
  positivity

theorem Main.nonrare (T : Main U V M D R S h) (H : Good M D R S)
    (co : BudgetMask.Colours D R S) (div : ¬100*D ∣ h) :
    100*D*M^4 ≤ 4*Mask.cost 20 2 2*(bin (add U V) h).card := by
  let N := n D (M^4)
  let a := (h:ℤ) % (60*N)
  let r := (h:ℤ) / (60*N)
  have hn : 0 < N := full_height H
  have e : (h:ℤ) = a+60*N*r := (rem _ _).symm
  have ha : ¬ p D ∣ a := by
    rintro ⟨t,et⟩
    apply div
    have eq : (100*(D:ℤ)) ∣ (h:ℤ) := by
      refine ⟨t+60*((M^4:ℕ):ℤ)*r,?_⟩
      rw [e,et]
      unfold N n p
      ring
    exact_mod_cast eq
  rw [bin_card]
  apply High.nonrare_count H co _ ha r T.g.Y
  intro w hw x y J ho
  obtain ⟨hb,hs,hf,hg,ii,iu,jj,ju,low⟩ := hw
  obtain ⟨u,ul,uu,G⟩ := T.groups x ho.1 y ho.2.1 J ho.2.2.1 ho.2.2.2.1
  let l := 60*N*y + 60*N*High.first J + (w.b+w.f)
  let s := w.s+N*12*w.i+N*w.j+w.g
  let t := 60*N*High.second x u + s
  have be := High.offset_range H (Or.inl hb) (Or.inl hf)
  have se := High.offset_range H (Or.inr hs) (Or.inr hg)
  have sb : 0 ≤ s ∧ s < 60*N := by
    change 0 ≤ w.s+w.g ∧ w.s+w.g < N at se
    unfold s
    constructor <;> linarith [mul_nonneg hn.le ii,mul_nonneg hn.le jj,
      mul_le_mul_of_nonneg_left (show w.i ≤ 4 by omega) hn.le,
      mul_le_mul_of_nonneg_left (show w.j ≤ 11 by omega) hn.le]
  have bounds : -T.g.w ≤ t-l ∧ t-l ≤ T.g.w :=
    wide hn T.width ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ul uu be.1 be.2 sb.1 sb.2
  have cc : T.g.T ∣ (h:ℤ)-(t-l) := by
    obtain ⟨k,eq⟩ := High.high_lift ho u
    rw [T.period]
    refine ⟨-k,?_⟩
    unfold t l s
    change w.s+N*12*w.i+N*w.j+w.g-w.b-w.f=a+5*12*N*w.e at low
    change _ = 75600*N*(-k)
    linarith only [e,low,congrArg (fun z : ℤ => N*z) eq]
  obtain ⟨i,j,il,iu',jl,ju',diff,_⟩ := Lift.lift_iff T.g l t bounds.1 bounds.2 cc
  let O := T.g.Y+N*(75600*T.g.t*i + 60*y + 60*High.first J)+(w.b+w.f)
  have start : O = T.g.left i+l := by
    unfold O l Lift.Grid.left
    rw [T.period]
    unfold N
    ring
  refine ⟨75600*T.g.t*i + 60*y + 60*High.first J,mem_filter.mpr ⟨?_,?_⟩⟩
  · change O ∈ _
    rw [start]
    convert put (G.red i il iu' w.b hb) (G.left _ hf) using 1
    unfold l N;ring
  · change O+(h:ℤ) ∈ _
    rw [start,diff,add_sub_cancel]
    convert put (G.blue j jl ju' w.s hs _ ii iu) (G.right _ jj ju _ hg) using 1
    unfold t s N;ring

lemma split_rare {D K : ℕ} {a : ℤ} (hn : 0 < n D K)
    (lo : 0 ≤ a) (up : a < 60*n D K) (hit : p D ∣ a) :
    ∃ t i j : ℤ, 0 ≤ t ∧ t < K ∧ 0 ≤ i ∧ i < 5 ∧ 0 ≤ j ∧ j < 12 ∧
      a = rare D K t 12 i j := by
  have hp : 0 < p D := by
    by_contra x
    exact (not_le.mpr hn) (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
  have hk : (0:ℤ) < K := by
    by_contra x
    exact (not_le.mpr hn) (mul_nonpos_of_nonneg_of_nonpos hp.le (by omega))
  obtain ⟨u,rfl⟩ := hit
  have ul : 0 ≤ u := nonneg_of_mul_nonneg_right lo hp
  have uu : u < 60*(K:ℤ) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold n at up
    linarith
  let z := u / (K:ℤ)
  have zl : 0 ≤ z := Int.ediv_nonneg ul hk.le
  have zu : z < 60 := by rw [show z=u/(K:ℤ) from rfl, Int.ediv_lt_iff_lt_mul hk]; exact uu
  refine ⟨u % K,z/12,z%12,Int.emod_nonneg _ hk.ne',Int.emod_lt_of_pos _ hk,
    by omega,by omega,by omega,by omega,?_⟩
  have eq := rem u (K:ℤ)
  have eq' : z%12+12*(z/12)=u/(K:ℤ) := rem _ _
  unfold rare n
  rw [←eq'] at eq
  linarith only [congrArg (fun t : ℤ => p D*t) eq]

theorem Main.rare_data (T : Main U V M D R S h) (H : Good M D R S)
    (div : 100*D ∣ h) : RareData U V M D R S h := by
  let N := n D (M^4)
  let a := (h:ℤ) % (60*N)
  let r := (h:ℤ) / (60*N)
  have hn : 0 < N := full_height H
  have e : (h:ℤ) = a+60*N*r := (rem _ _).symm
  have lo : 0 ≤ a := Int.emod_nonneg _ (by positivity)
  have up : a < 60*N := Int.emod_lt_of_pos _ (by positivity)
  have hit : p D ∣ a := by
    have dv : 100*(D:ℤ) ∣ (h:ℤ) := by exact_mod_cast div
    obtain ⟨t,et⟩ := dv
    refine ⟨t-60*((M^4:ℕ):ℤ)*r,?_⟩
    unfold N n at e
    unfold p at e ⊢
    linarith only [e,et]
  obtain ⟨t,i,j,tl,tu,il,iu,jl,ju,eq⟩ := split_rare hn lo up hit
  obtain ⟨x,y,J,ho⟩ := High.solvable r 0
  obtain ⟨u,ul,uu,G⟩ := T.groups x ho.1 y ho.2.1 J ho.2.2.1 ho.2.2.2.1
  refine ⟨T.g,_,_,_,t,i,j,G,tl,tu,il,iu,jl,ju,?_⟩
  rw [←eq]
  have bd := wide hn T.width ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ul uu
    (le_refl 0) hn lo up
  simp only [add_zero] at bd
  refine ⟨bd.1,bd.2,?_⟩
  obtain ⟨k,z⟩ := High.high_lift ho u
  rw [T.period]
  refine ⟨-k,?_⟩
  unfold N at e
  linarith only [e,congrArg (fun t : ℤ => n D (M^4)*t) z]

#print axioms Main.nonrare
#print axioms split_rare
#print axioms Main.rare_data
end Lower

