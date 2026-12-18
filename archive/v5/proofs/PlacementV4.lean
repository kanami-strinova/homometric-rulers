import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Interval

/-!
Integer placement and budget calculations for the uniform-budget construction.
The results below are arithmetic and combinatorial lemmas, not a formalization
of the analytic or probabilistic parts of the manuscript.
-/

open Finset

namespace PlacementV4



/-! ### Choosing N with a fixed lower threshold -/

/-- The first (large) admissible test index is `t * N₀ + 1`.
The output is maximal among positive integers congruent to one modulo t.
The upper inequality is strict even when the lower inequality is tight. -/
theorem chooseN (E T K t N₀ : ℤ)
    (hT : 1 ≤ T) (hK : 0 ≤ K) (ht : 1 ≤ t)
    (hN₀ : t^2 + K*t < N₀)
    (htest : T*((t*N₀ + 1)^2 + K*(t*N₀ + 1)) ≤ E) :
    ∃ N q : ℤ, N₀ ≤ N ∧ 0 ≤ q ∧ N = t*q + 1 ∧
      T*(N^2 + K*N) ≤ E ∧ E < T*(N^2 + (K+2*t+1)*N) ∧
      ∀ r : ℤ, 0 ≤ r → T*((t*r+1)^2 + K*(t*r+1)) ≤ E → t*r+1 ≤ N := by
  let P : ℕ → Prop := fun j => T*((t*(j : ℤ)+1)^2 + K*(t*(j : ℤ)+1)) ≤ E
  have hc : 0 ≤ N₀ := by nlinarith
  have bound : ∀ r : ℤ, 0 ≤ r → T*((t*r+1)^2 + K*(t*r+1)) ≤ E → r ≤ E := by
    intro r hr he
    have hx : r+1 ≤ t*r+1 := by nlinarith
    have hy : r ≤ (t*r+1)^2 + K*(t*r+1) := by
      nlinarith [mul_nonneg hK (show 0 ≤ t*r+1 by omega),
        mul_nonneg (show 0 ≤ t*r+1 by omega) (show 0 ≤ t*r+1-1 by omega)]
    nlinarith
  have htest' : P N₀.toNat := by simpa [P, Int.toNat_of_nonneg hc] using htest
  have hce : N₀.toNat ≤ E.toNat := by have := bound _ hc htest; omega
  classical
  let q : ℤ := Nat.findGreatest P E.toNat
  let N := t*q+1
  have hq : N₀ ≤ q := by
    have := Nat.le_findGreatest hce htest'
    dsimp [q]
    omega
  have hn : N₀ ≤ N := by dsimp [N]; nlinarith
  have hmax (r : ℤ) (hr : 0 ≤ r) (he : T*((t*r+1)^2 + K*(t*r+1)) ≤ E) : t*r+1 ≤ N := by
    have hre : r.toNat ≤ E.toNat := by have := bound _ hr he; omega
    have hpr : P r.toNat := by simpa [P, Int.toNat_of_nonneg hr] using he
    have hrq : r ≤ q := by
      have := Nat.le_findGreatest hre hpr
      dsimp [q]
      omega
    dsimp [N]
    nlinarith
  refine ⟨N, q, hn, by omega, rfl, Nat.findGreatest_spec hce htest', ?_, hmax⟩
  have hnext : E < T*((N+t)^2 + K*(N+t)) := by
    by_contra! bad
    have h := hmax (q+1) (by omega) (by rwa [show t*(q+1)+1 = N+t by dsimp [N]; ring])
    dsimp [N] at h
    linarith
  exact hnext.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by omega))

/-- Concrete arithmetic slack for the long end. The hypotheses on `g`
are just the upper-rounding inequalities defining the number of copies. -/
theorem margins (d E v T N C K t w g ℓ : ℤ)
    (hd : E = d-1-v) (hT : 0 < T) (hN : 0 < N)
    (hc : 0 ≤ C-t-1) (hK : C ≤ K)
    (hsmall : v+w < T*N)
    (hl : T*(N^2 + K*N) ≤ E) (hu : E < T*(N^2 + (K+2*t+1)*N))
    (hceil : (K+2*t+3)*T*N ≤ ℓ*g)
    (hprev : ℓ*g < (K+2*t+3)*T*N + g) :
    d-1-(T*(N^2 + (C-t-1)*N)-w) < ℓ*g ∧
    T*(N^2 - (2*t+3)*N)-g ≤ E-ℓ*g ∧
    T*(N^2 + C*N) + w ≤ d-1 + w - v := by
  have hmono := mul_nonneg (show 0 ≤ C-t-1 from hc) (show 0 ≤ T*N by positivity)
  have hmono' := mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ T*N by positivity)
  constructor
  · linarith [show 0 < T*N by positivity]
  constructor <;> linarith


/-! ### Avoiding all right-cap translates with a single phase -/

/-- An integer interval [a,b) forbids at most b-a residues per candidate.
A good shift avoids *all* translates, without restricting the copy index. -/
theorem choosePhase (g J a b : ℤ) (f : ℤ → ℤ)
    (hJ : 0 ≤ J) (hab : a ≤ b) (hsize : J*(b-a) < g) :
    ∃ θ : ℤ, 0 ≤ θ ∧ θ < g ∧
      ∀ i : ℤ, 0 ≤ i → i < J → ∀ k : ℤ, θ+f i+g*k < a ∨ b ≤ θ+f i+g*k := by
  let codes := range J.toNat ×ˢ range (b-a).toNat
  let bad := codes.image fun x => ((a + (x.2 : ℤ) - f x.1) % g).toNat
  have hg : 0 < g := by nlinarith
  have hcard : bad.card < (range g.toNat).card := by
    refine lt_of_le_of_lt card_image_le ?_
    simp only [codes, card_product, card_range]
    have hcast : (J.toNat : ℤ)*((b-a).toNat : ℤ) < (g.toNat : ℤ) := by
      simpa only [Int.toNat_of_nonneg hJ, Int.toNat_of_nonneg (sub_nonneg.mpr hab),
        Int.toNat_of_nonneg hg.le] using hsize
    exact_mod_cast hcast
  have hnot : ¬ range g.toNat ⊆ bad := fun h => (not_le_of_lt hcard) (card_le_card h)
  obtain ⟨u, hu, hub⟩ := not_subset.mp hnot
  have hθ : (u : ℤ) < g := by have := mem_range.mp hu; omega
  refine ⟨u, by omega, hθ, ?_⟩
  intro i hi hi' k
  by_contra! h
  apply hub
  let r := (u : ℤ)+f i+g*k-a
  have hr : 0 ≤ r ∧ r < b-a := by dsimp [r]; omega
  refine mem_image.mpr ⟨(i.toNat, r.toNat), ?_, ?_⟩
  · simp only [codes, mem_product, mem_range]
    omega
  · dsimp only
    rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hr.1,
      show a+r-f i = u+g*k by dsimp [r]; ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hθ]
    simp

/-- P is the last type-two start before the shift θ. The right point y
belongs to a translate of [E-r+1,E+v]. Every x is from an interval of
width w. The conclusion is strict separation on the integer line. -/
theorem separateLate (g J E r v P T N w R : ℤ)
    (hJ : 0 ≤ J) (hr : 0 ≤ r+w+v+2*R)
    (hsize : J*(r+w+v+2*R) < g) :
    ∃ θ : ℤ, 0 ≤ θ ∧ θ < g ∧
      ∀ i : ℤ, 0 ≤ i → i < J → ∀ k x y : ℤ,
        P+θ-T*N*i ≤ x → x ≤ P+θ-T*N*i+w →
        E-r+1-g*k ≤ y → y ≤ E+v-g*k → x+R < y ∨ y+R < x := by
  obtain ⟨θ,h0,h1,hgood⟩ := choosePhase g J (E-r+1-w-R) (E+v+R+1)
    (fun i => P-T*N*i) hJ (by omega)
    (by rwa [show E+v+R+1-(E-r+1-w-R)=r+w+v+2*R by ring])
  refine ⟨θ,h0,h1,?_⟩
  intro i hi hi' k x y hx hx' hy hy'
  have := hgood i hi hi' k
  omega


/-- Uniform candidate cutoff. This also covers the case N is a fixed
sufficiently large constant while n and the dimension tend to infinity.
Here r = B₀ T, R is the requested separation, U is max U₀. -/
theorem mainRightPhase (g E r v U T N C t w R ℓ : ℤ)
    (hT : 0 < T) (ht : 0 < t) (hC : C = 2*t) (hN : C+3*t+8 ≤ N)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hR : 0 ≤ R) (hr : 0 < r)
    (hrg : r ≤ g)
    (hs : (2*C+2*t+6)*(r+w+v+2*R) < g)
    (hg : g ≤ T*N)
    (hU : 4*g + U + w + R ≤ (C+3)*T*N)
    (hl : T*(N^2 + (4*C+8)*N) ≤ E)
    (hcap : T*(N^2-(2*t+3)*N)-g ≤ E-ℓ*g) :
    ∃ θ : ℤ, 0 ≤ θ ∧ θ < g ∧
      ∀ i x k y : ℤ, 0 ≤ i → i < N → 0 ≤ k → k < ℓ →
      E-r+1-g*k ≤ y → y ≤ E+v-g*k →
      let Y := 3*g+U+θ
      (x ≤ Y+T*t*i+w ∨
        (Y+T*(C*N+N*i) ≤ x ∧ x ≤ Y+T*(C*N+N*i)+w)) →
      x < E ∧ (x+R < y ∨ y+R < x) := by
  let P := 3*g+U+T*(C*N+N*(N-1))
  let J := 2*C+2*t+6
  have hNp : 0 < N := by omega
  have hTN : 0 < T*N := by positivity
  obtain ⟨θ,h0,h1,hgood⟩ := separateLate g J E r v P T N w R
    (by dsimp [J]; omega) (by omega) hs
  refine ⟨θ,h0,h1,?_⟩
  intro i x k y hi hi' _hk hk' hy hy'
  dsimp only
  have hymin : T*(N^2-(2*t+3)*N)-g < y := by
    have := mul_le_mul_of_nonneg_left (show k+1 ≤ ℓ by omega) (show 0 ≤ g by omega)
    linarith
  have hcmp : T*(N^2+(2*C+2)*N) ≤ E := by
    have := mul_nonneg (show 0 ≤ 2*C+6 by omega) hTN.le
    linarith
  rintro (hx|⟨hx,hx'⟩)
  · have hupper : x+R < T*(N^2-(2*t+3)*N)-g := by
      have hn := mul_nonneg (show 0 ≤ N-(C+3*t+8) by omega) hTN.le
      have hiu := mul_le_mul_of_nonneg_left hi'.le (show 0 ≤ T*t by positivity)
      linarith
    have hle : T*(N^2-(2*t+3)*N)-g ≤ E := by
      have := mul_nonneg (show 0 ≤ 2*C+2+(2*t+3) by omega) hTN.le
      linarith
    omega
  · have hxmax : x+R < T*(N^2+(2*C+2)*N) := by
      have := mul_le_mul_of_nonneg_left (show i ≤ N-1 by omega) hTN.le
      linarith
    refine ⟨by omega, ?_⟩
    by_cases hj : N-1-i < J
    · have eq : P+θ-T*N*(N-1-i) = 3*g+U+θ+T*(C*N+N*i) := by dsimp [P]; ring
      exact hgood (N-1-i) (by omega) hj k x y (by rwa [eq]) (by rwa [eq]) hy hy'
    · have := mul_le_mul_of_nonneg_left (le_of_not_gt hj) hTN.le
      dsimp [J] at this
      left
      linarith


/-! ### Mixed-radix long-end coverage, with actual ordinary differences -/

private theorem splitDigit (q A B : ℤ) (ha : 0 < A) (hq : 0 ≤ q) (hu : q < A*B) :
    ∃ x y : ℤ, 0 ≤ x ∧ x < A ∧ 0 ≤ y ∧ y < B ∧ q = x+A*y := by
  refine ⟨q%A, q/A, Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha,
    Int.ediv_nonneg hq ha.le, (Int.ediv_lt_iff_lt_mul ha).mpr ?_, (Int.emod_add_ediv _ _).symm⟩
  rwa [mul_comm]

/-- Deficit q in units n. Set H = τ/z, B = B₀, b = b₀.
The five places are 1, z, τ, Bτ and Bτb. -/
theorem capDigits (q z H B b ℓ : ℤ)
    (hz : 0 < z) (hh : 0 < H) (hB : 0 < B) (hb : 0 < b)
    (hq : 0 ≤ q) (hu : q < ℓ*(B*(z*H)*b)) :
    ∃ j u r s k : ℤ, 0 ≤ j ∧ j < z ∧ 0 ≤ u ∧ u < H ∧
      0 ≤ r ∧ r < B ∧ 0 ≤ s ∧ s < b ∧ 0 ≤ k ∧ k < ℓ ∧
      q = j + z*u + (z*H)*r + (B*(z*H))*s + (B*(z*H)*b)*k := by
  obtain ⟨j, q₁, hj, hj', h₁, h₁', e⟩ :=
    splitDigit q z (H*(B*(b*ℓ))) hz hq (by linarith)
  obtain ⟨u, q₂, hu, hu', h₂, h₂', e₁⟩ := splitDigit q₁ H (B*(b*ℓ)) hh h₁ h₁'
  obtain ⟨r, q₃, hr, hr', h₃, h₃', e₂⟩ := splitDigit q₂ B (b*ℓ) hB h₂ h₂'
  obtain ⟨s, k, hs, hs', hk, hk', e₃⟩ := splitDigit q₃ b ℓ hb h₃ h₃'
  refine ⟨j,u,r,s,k,hj,hj',hu,hu',hr,hr',hs,hs',hk,hk',?_⟩
  rw [e,e₁,e₂,e₃]
  ring

/-- An ordered pair placed at the two caps. The low offsets α,β are
interchanged on reflection. Distinct ordered low sums give distinct pairs
even when the two sums have the same value. -/
def caps (E n z B T g u s r k α β a c : ℤ) : ℤ × ℤ :=
  (n*z*u+a+B*T*s+α, E-c-T*r-g*k+β)

theorem capsInject (E n z B T g u s r k α β a c a' c' : ℤ)
    (h : caps E n z B T g u s r k α β a c = caps E n z B T g u s r k α β a' c') :
    a = a' ∧ c = c' := by
  simp only [caps, Prod.mk.injEq] at h
  omega

/-- For any coarse deficit in [0,ℓg), exhibit common digits for both
orientations and all low offsets. The last group contributes
v-(n*j+maxG-γ) and the first contributes f. -/
theorem terminalPairs (E v n z H B b ℓ T g q : ℤ)
    (hn : 0 < n) (hz : 0 < z) (hh : 0 < H) (hB : 0 < B) (hb : 0 < b)
    (hT : T = n*(z*H)) (hg : g = B*T*b) (hq : 0 ≤ q) (hu : n*q < ℓ*g) :
    ∃ j u r s k : ℤ, 0 ≤ j ∧ j < z ∧ 0 ≤ u ∧ u < H ∧
      0 ≤ r ∧ r < B ∧ 0 ≤ s ∧ s < b ∧ 0 ≤ k ∧ k < ℓ ∧
      ∀ f maxG γ a c : ℤ,
        let last := n*j+maxG-γ
        let plus := caps E n z B T g u s r k f (v-last) a c
        let reflected := caps E n z B T g u s r k last (v-f) a c
        let lag := E+v-(n*q+f+(maxG-γ)+a+c)
        plus.2 - plus.1 = lag ∧ reflected.2 - reflected.1 = lag := by
  have hbound : q < ℓ*(B*(z*H)*b) := by
    apply lt_of_mul_lt_mul_left _ hn.le
    rw [hg,hT] at hu
    linarith
  obtain ⟨j,u,r,s,k,hj,hj',hu,hu',hr,hr',hs,hs',hk,hk',he⟩ :=
    capDigits q z H B b ℓ hz hh hB hb hq hbound
  refine ⟨j,u,r,s,k,hj,hj',hu,hu',hr,hr',hs,hs',hk,hk',?_⟩
  intro f maxG γ a c
  dsimp only [caps]
  rw [he,hg,hT]
  constructor <;> ring



/-! ### Multiples of p in exceptional intervals -/

/-- A union of I.card half-open intervals of length p*B contains at most
I.card*B multiples of p, regardless of the offsets, including negative ones. -/
theorem countExceptions (S I : Finset ℤ) (p : ℤ) (B : ℕ) (hp : 0 < p)
    (hm : ∀ x ∈ S, p ∣ x)
    (hcov : ∀ x ∈ S, ∃ a ∈ I, a ≤ x ∧ x < a+p*B) :
    S.card ≤ I.card*B := by
  let bad := (I ×ˢ range B).image fun u => u.1+(-u.1)%p+p*(u.2 : ℤ)
  have hsub : S ⊆ bad := by
    intro x hx
    obtain ⟨a,ha,hlo,hhi⟩ := hcov x hx
    obtain ⟨k,hk⟩ := hm x hx
    obtain ⟨r,s,hr,hr',hs,hs',he⟩ :=
      splitDigit (x-a) p B hp (by omega) (by omega)
    have heq : (-a)%p = r := by
      rw [show -a = r+p*(s-k) by linarith, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hr hr']
    refine mem_image.mpr ⟨(a,s.toNat), mem_product.mpr ⟨ha, mem_range.mpr (by omega)⟩, ?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg hs, heq]
    omega
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- The constant C absorbs fixed template factors, and b may be ceil(sqrt N).
If p divides n then the cutoff 2*C²*D*b ≤ N has no dependence on p.
A selected set of size at least n*N²/(C*p) retains at least half that bound. -/
theorem retainSelected (S I : Finset ℤ) (n p N C D b m : ℕ)
    (hp : 0 < p) (hn : n = p*m)
    (hm : ∀ x ∈ S, (p : ℤ) ∣ x)
    (hi : I.card ≤ C*N*b)
    (hs : n*N^2 ≤ C*p*S.card)
    (hN : 2*C^2*D*b ≤ N) :
    let clean := S.filter fun x => ¬ ∃ a ∈ I, a ≤ x ∧ x < a+(D : ℤ)*n
    n*N^2 ≤ 2*C*p*clean.card := by
  classical
  let bad := S.filter fun x => ∃ a ∈ I, a ≤ x ∧ x < a+(D : ℤ)*n
  have hb : bad.card ≤ I.card*(D*m) := by
    apply countExceptions bad I p (D*m) (by exact_mod_cast hp)
    · exact fun x hx => hm x (mem_filter.mp hx).1
    · intro x hx
      obtain ⟨a,ha,h1,h2⟩ := (mem_filter.mp hx).2
      refine ⟨a,ha,h1,?_⟩
      rw [hn] at h2
      push_cast at h2 ⊢
      linarith
  have he : 2*C*p*bad.card ≤ n*N^2 := by
    calc
      _ ≤ 2*C*p*(C*N*b*(D*m)) :=
        Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ hi))
      _ = (2*C^2*D*b)*(p*m*N) := by ring
      _ ≤ N*(p*m*N) := Nat.mul_le_mul_right _ hN
      _ = n*N^2 := by rw [hn]; ring
  dsimp only
  have hf := filter_card_add_filter_neg_card_eq_card
    (s := S) (fun x => ∃ a ∈ I, a ≤ x ∧ x < a+(D : ℤ)*n)
  change bad.card + _ = _ at hf
  rw [← hf] at hs
  linarith


/-! ### Short lags -/

/-- The first coordinate is then unique, and the second follows by cancellation. -/
def Direct (B V : Finset ℤ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ u ∈ V, ∀ v ∈ V, x+u = y+v → x = y

/-- A maximum cardinality direct subfamily containing zero is sufficient.
The argument only needs maximality under adding one point. -/
theorem shortBase (D V : Finset ℤ) (hd : 0 ∈ D) (hv : 0 ∈ V) :
    ∃ B : Finset ℤ, B ⊆ D ∧ 0 ∈ B ∧ Direct B V ∧
      ∀ x ∈ D, ∃ b ∈ B, ∃ u ∈ V, ∃ v ∈ V, x = b+u-v := by
  classical
  let S := D.powerset.filter fun B => 0 ∈ B ∧ Direct B V
  have hS : S.Nonempty := by
    refine ⟨{0}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hd),
      by simp, ?_⟩⟩
    intro x hx y hy _a _ha _b _hb _eq
    simp only [mem_singleton] at hx hy
    omega
  obtain ⟨B,hB,hmax⟩ := S.exists_max_image card hS
  obtain ⟨hb,h0,hdirect⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hb,h0,hdirect,?_⟩
  intro x hx
  by_cases hxB : x ∈ B
  · exact ⟨x,hxB,0,hv,0,hv,by omega⟩
  by_contra hbad
  have hnew : Direct (insert x B) V := by
    intro a ha₀ b hb₀ u hu v hv' e
    rcases mem_insert.mp ha₀ with rfl|ha <;> rcases mem_insert.mp hb₀ with rfl|hb'
    · rfl
    · exact False.elim (hbad ⟨b,hb',v,hv',u,hu,by omega⟩)
    · exact False.elim (hbad ⟨a,ha,u,hu,v,hv',by omega⟩)
    · exact hdirect a ha b hb' u hu v hv' e
  have hsub : insert x B ⊆ D := insert_subset hx (mem_powerset.mp hb)
  have le := hmax (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hsub,
    mem_insert_of_mem h0,hnew⟩)
  rw [card_insert_of_not_mem hxB] at le
  omega

/-- Ruler [0,a-1] ∪ a[1,a]. Zero can also be used as the upper endpoint. -/
theorem smallRuler (q a : ℤ) (ha : 0 < a) (hq : 0 ≤ q) (hu : q ≤ a^2) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < a ∧ 0 ≤ j ∧ j ≤ a ∧ q = a*j-i := by
  by_cases h : q = 0
  · exact ⟨0,0,by omega,ha,by omega,ha.le,by simp [h]⟩
  obtain ⟨r,s,hr,hr',hs,hs',e⟩ :=
    splitDigit (q-1) a a ha (by omega) (by linarith)
  exact ⟨a-1-r,s+1,by omega,by omega,by omega,by omega,by linarith⟩

/-- Rounded coarse difference with positive or negative residual. -/
theorem shortDigits (q a v : ℤ) (ha : 0 < a) (hv : 0 ≤ v)
    (hq : 0 ≤ q) (hu : q ≤ (2*v+1)*a^2+v) :
    ∃ i j r : ℤ, 0 ≤ i ∧ i < a ∧ 0 ≤ j ∧ j ≤ a ∧ -v ≤ r ∧ r ≤ v ∧
      q = (2*v+1)*(a*j-i)+r := by
  obtain ⟨r,k,hr,hr',hk,hk',e⟩ :=
    splitDigit (q+v) (2*v+1) (a^2+1) (by omega) (by omega) (by linarith)
  obtain ⟨i,j,hi,hi',hj,hj',he⟩ := smallRuler k a ha hk (by omega)
  exact ⟨i,j,r-v,hi,hi',hj,hj',by omega,by omega,by rw [← he]; omega⟩


/-! ### Closing the budget, including real Q and nonintegral target scales -/

/-- Given k ≤ A n N and n N² ≤ d, the ceiling Qd on k² follows with
C ≥ A². The premise n N² ≤ d follows from the lower placement inequality. -/
theorem sampleBudget (k n N d A C Q : ℝ)
    (hk : 0 ≤ k) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hcount : k ≤ A*n*N) (hfit : n*N^2 ≤ d)
    (hC : A^2 ≤ C) (hq : C*n ≤ Q) :
    k^2 ≤ Q*d := by
  calc
    _ ≤ (A*n*N)^2 := pow_le_pow_left₀ hk hcount 2
    _ = A^2*n*(n*N^2) := by ring
    _ ≤ A^2*n*d := mul_le_mul_of_nonneg_left hfit (by positivity)
    _ ≤ C*n*d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hn) hd
    _ ≤ Q*d := mul_le_mul_of_nonneg_right hq hd

/-- Floor on a positive integer grid. Bounding X by the dimension avoids
any separate real-to-integer rounding hypothesis. -/
theorem gridFloor (d s : ℕ) (X : ℝ)
    (hs : 0 < s) (hX : 0 ≤ X) (hd : X ≤ d) :
    ∃ n : ℕ, s ∣ n ∧ (n : ℝ) ≤ X ∧ X < (n : ℝ)+s := by
  classical
  let P : ℕ → Prop := fun k => ((s*k : ℕ) : ℝ) ≤ X
  let k := Nat.findGreatest P d
  have h0 : P 0 := by simpa only [P,mul_zero,Nat.cast_zero]
  have hstep : ¬ P (k+1) := by
    intro h
    have hle : s*(k+1) ≤ d := by exact_mod_cast (le_trans h hd)
    have hkd : k+1 ≤ d := (Nat.le_mul_of_pos_left (k+1) hs).trans hle
    exact Nat.findGreatest_is_greatest (show k < k+1 by omega) hkd h
  refine ⟨s*k, dvd_mul_right _ _, Nat.findGreatest_spec (Nat.zero_le d) h0, ?_⟩
  change ¬ (((s*(k+1) : ℕ) : ℝ) ≤ X) at hstep
  rw [mul_add,mul_one,Nat.cast_add] at hstep
  exact lt_of_not_ge hstep

/-- The largest grid multiple below Q/C, with explicit size loss.
Take s = 2pb and assume Q ≥ 2Cs. -/
theorem gapBudget (d s : ℕ) (C Q : ℝ)
    (hs : 0 < s) (hC : 1 ≤ C) (hQ : 2*C*s ≤ Q) (hd : Q ≤ d) :
    ∃ n : ℕ, s ∣ n ∧ C*n ≤ Q ∧ Q < C*((n : ℝ)+s) ∧
      Q ≤ 2*C*n ∧ C*n ≤ d := by
  have hc : 0 < C := by linarith
  have hq : 0 ≤ Q := le_trans (by positivity) hQ
  have hu : Q/C ≤ d := (div_le_iff₀ hc).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨n,hdiv,lo,hi⟩ := gridFloor d s (Q/C) hs (by positivity) hu
  have h1 : C*n ≤ Q := by linarith [(le_div_iff₀ hc).mp lo]
  have h2 : Q < C*((n : ℝ)+s) := by linarith [(div_lt_iff₀ hc).mp hi]
  exact ⟨n,hdiv,h1,h2,by linarith,h1.trans hd⟩

/-- MA target X = min(Q^(1/5), δ^(-1/2)) is described by X^5 ≤ Q
and δ X² ≤ 1. The same argument covers δ = 0. For X above threshold
the actual rounded M stays within a factor two of cX. -/
theorem maBudget (d : ℕ) (X c C δ Q : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hscale : 1200*C*c^5 ≤ 1)
    (hδ : 0 ≤ δ) (hδX : δ*X^2 ≤ 1) (hX : 20 ≤ c*X)
    (hQ : X^5 ≤ Q) (hd : Q ≤ d) :
    ∃ M n : ℕ, 10 ∣ M ∧ 10 ≤ M ∧ (M : ℝ) ≤ c*X ∧ c*X < (M : ℝ)+10 ∧
      δ*(M : ℝ)^2 ≤ 1 ∧ n = 100*(6*M+6)*M^4 ∧ C*n ≤ Q ∧ C*n ≤ d ∧
      (c*X)^3 ≤ 8*(M : ℝ)^3 := by
  have hpos : 0 < X := pos_of_mul_pos_right (by linarith : 0 < c*X) hc.le
  have hx : c*X ≤ X := by nlinarith
  have hx5 : X ≤ X^5 := by
    have h1 : 1 ≤ X := by linarith
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 4
    norm_num at h2
    nlinarith
  obtain ⟨M, hm, hmu, hml⟩ := gridFloor d 10 (c*X) (by decide)
    (by positivity) (hx.trans (hx5.trans (hQ.trans hd)))
  norm_num at hml
  have hm10 : (10 : ℝ) ≤ M := by linarith
  have hMX := hmu.trans hx
  have hδM := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg M) hMX 2) hδ).trans hδX
  let n := 100*(6*M+6)*M^4
  have hfit : C*n ≤ Q := by
    have hbound : (n : ℝ) ≤ 1200*(M : ℝ)^5 := by
      dsimp [n]
      push_cast
      have hv := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M by linarith)
        (show 0 ≤ (M : ℝ)^4 by positivity)
      linarith
    calc
      _ ≤ C*(1200*(M : ℝ)^5) := mul_le_mul_of_nonneg_left hbound (by linarith)
      _ ≤ C*(1200*(c*X)^5) := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg M) hmu 5
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num)) (by linarith)
      _ = (1200*C*c^5)*X^5 := by ring
      _ ≤ 1*X^5 := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ ≤ Q := by simpa only [one_mul]
  refine ⟨M,n,hm,by exact_mod_cast hm10,hmu,hml,hδM,rfl,hfit,hfit.trans hd,?_⟩
  have := pow_le_pow_left₀ (show 0 ≤ c*X by positivity)
    (show c*X ≤ 2*(M : ℝ) by linarith) 3
  linarith


/-! ### Fixed sufficient thresholds (no limit in N is required) -/

/-- Uniform in n,d,v with the high-template constants and the desired N₀
fixed first. A single explicit linear threshold on d forces N ≥ N₀,
n*N² ≤ d for the budget, and d ≤ const*n*N² for counting clean lags. -/
theorem uniformN (n d v τ V K t N₀ : ℤ)
    (hn : 1 ≤ n) (hτ : 1 ≤ τ) (hv : 0 ≤ v) (hv' : v ≤ V*n)
    (hK : 0 ≤ K) (ht : 1 ≤ t) (hN₀ : t^2+K*t < N₀)
    (hd : (τ*((t*N₀+1)^2+K*(t*N₀+1))+V+1)*n ≤ d) :
    ∃ N q : ℤ, N₀ ≤ N ∧ 0 ≤ q ∧ N = t*q+1 ∧
      (τ*n)*(N^2+K*N) ≤ d-1-v ∧
      d-1-v < (τ*n)*(N^2+(K+2*t+1)*N) ∧
      n*N^2 ≤ d ∧ d ≤ (τ*(K+2*t+2)+V+1)*n*N^2 := by
  have hT : 1 ≤ τ*n := by nlinarith
  obtain ⟨N,q,hN,hq,he,hl,hu,_⟩ := chooseN (d-1-v) (τ*n) K t N₀ hT hK ht hN₀ (by linarith)
  have hnp : 1 ≤ N := by nlinarith
  have hpos : 0 ≤ N^2-N := by nlinarith
  have hlow : n*N^2 ≤ d := by
    have h1 := mul_nonneg (show 0 ≤ τ*n-n by nlinarith) (sq_nonneg N)
    have h2 := mul_nonneg (show 0 ≤ τ*n by omega) (show 0 ≤ K*N by positivity)
    linarith
  refine ⟨N,q,hN,hq,he,hl,hu,hlow,?_⟩
  have h1 := mul_nonneg (show 0 ≤ τ*n*(K+2*t+1) by positivity) hpos
  have h2 := mul_nonneg (show 0 ≤ V*n+n by omega) (show 0 ≤ N^2-1 by omega)
  linarith

/-- If b is the rounded-up square root, N ≥ (A+2)² ensures both
A < b and A*b ≤ N. This one cutoff deals with phase and exception losses. -/
theorem sqrtSlack (A b N : ℤ)
    (hA : 0 ≤ A) (hN : (A+2)^2 ≤ N)
    (hprev : (b-1)^2 < N) (hnext : N ≤ b^2) :
    A < b ∧ A*b ≤ N := by
  have hb : 0 < b := by nlinarith
  have h : A+2 ≤ b := by
    by_contra! h'
    have := mul_pos (show 0 < A+2-b by omega) (show 0 < A+2+b by omega)
    linarith
  constructor
  · omega
  · nlinarith

/-- Explicit phase slack. Take r = B*T and g = r*b.
The short-block overhang is bounded by L*T*b, and H*T controls
w+v+2R. The same b covers all three inequalities in mainRightPhase. -/
theorem phaseSlack (T C N t w v R B b H L U : ℤ)
    (hT : 0 < T) (hB : 1 ≤ B) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hwidth : w+v+2*R ≤ H*T) (hU : U ≤ (C+2)*T*N+L*T*b)
    (hprev : (b-1)^2 < N) (hnext : N ≤ b^2)
    (hN : ((2*C+2*t+6)*(B+H) + 4*B+L+H + 2)^2 ≤ N) :
    (2*C+2*t+6)*(B*T+w+v+2*R) < B*T*b ∧
    B*T*b ≤ T*N ∧ 4*(B*T*b)+U+w+R ≤ (C+3)*T*N := by
  let J := 2*C+2*t+6
  have hj : 0 ≤ J*(B+H) := by dsimp [J]; positivity
  obtain ⟨h1,h2⟩ := sqrtSlack (J*(B+H)+4*B+L+H) b N (by omega) hN hprev hnext
  have hb : 1 ≤ b := by omega
  have hl : (4*B+L+H)*b ≤ N := by nlinarith
  have hs : J*(B+H) < B*b := by nlinarith
  constructor
  · have hh := mul_le_mul_of_nonneg_left hwidth (show 0 ≤ J by dsimp [J]; omega)
    have := mul_lt_mul_of_pos_right hs hT
    dsimp [J] at hh this
    linarith
  constructor
  · have := mul_le_mul_of_nonneg_left (show B*b ≤ N by nlinarith) hT.le
    linarith
  · have hh := mul_le_mul_of_nonneg_left hl hT.le
    have := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (show 0 ≤ H*T by positivity)
    linarith


/-- The ceiling in ℓ, including the exact-divisibility endpoint. -/
theorem ceilCopies (y g : ℤ) (hy : 0 < y) (hg : 0 < g) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ y ≤ ℓ*g ∧ ℓ*g < y+g := by
  let ℓ := -((-y)/g)
  have he := Int.emod_add_ediv (-y) g
  have hl := Int.emod_nonneg (-y) hg.ne'
  have hu := Int.emod_lt_of_pos (-y) hg
  have h : y ≤ ℓ*g ∧ ℓ*g < y+g := by dsimp [ℓ]; constructor <;> linarith
  exact ⟨ℓ, pos_of_mul_pos_left (hy.trans_le h.1) hg.le, h⟩

/-- The two square-root ceilings, stated as exact integer inequalities.
Use e = 1, y = N for b, and e = 2v_*+1, y = (C+2)τN for a. -/
theorem ceilSqrt (e y : ℤ) (he : 1 ≤ e) (hy : 1 ≤ y) :
    ∃ a : ℤ, 0 < a ∧ e*(a-1)^2 < y ∧ y ≤ e*a^2 := by
  let P : ℕ → Prop := fun k => y ≤ e*(k : ℤ)^2
  have hx : ∃ k, P k := by
    refine ⟨y.toNat, ?_⟩
    dsimp [P]
    rw [Int.toNat_of_nonneg (by omega)]
    nlinarith [mul_nonneg (show 0 ≤ e-1 by omega) (sq_nonneg y)]
  classical
  let a := Nat.find hx
  have ha : y ≤ e*(a : ℤ)^2 := Nat.find_spec hx
  have hp : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at ha
    simp at ha
    omega
  have hp' : ¬P (a-1) := Nat.find_min hx (show a-1 < a by omega)
  dsimp [P] at hp'
  rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at hp'
  exact ⟨a,by omega,lt_of_not_ge hp',ha⟩

/-- A concrete O(T*b) allowance in phaseSlack. Write A = (C+2)*τ,
e = 2v_*+1, T = nτ. The elementary U bound uses B ⊆ [0,v_*]
and W₀ ⊆ [0,n-1]. -/
theorem shortOverhang (A e v a b n τ N U : ℤ)
    (hA : 1 ≤ A) (he : 1 ≤ e) (hv : 0 ≤ v) (hn : 1 ≤ n) (hτ : 1 ≤ τ)
    (hb : 1 ≤ b) (hb' : N ≤ b^2)
    (hprev : e*(a-1)^2 < A*N) (hU : U ≤ n*(v+e*a^2+1)) :
    a ≤ A*b ∧ U ≤ A*n*N + (2*e*A+v+1)*(n*τ)*b := by
  have hsq : (a-1)^2 < (A*b)^2 := by
    have h1 := mul_nonneg (show 0 ≤ e-1 by omega) (sq_nonneg (a-1))
    have h2 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ A by omega)
    have h3 := mul_nonneg (show 0 ≤ A^2-A by nlinarith) (sq_nonneg b)
    linarith
  have ha : a ≤ A*b := by
    by_contra! h
    have := pow_le_pow_left₀ (show 0 ≤ A*b by positivity) (show A*b ≤ a-1 by omega) 2
    omega
  refine ⟨ha,?_⟩
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*e by omega)
  have h2 := mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ v+1 by omega)
  have h3 : v+e*a^2+1 ≤ A*N + (2*e*A+v+1)*b := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ n by omega)
  have h5 := mul_nonneg (show 0 ≤ τ-1 by omega) (show 0 ≤ (2*e*A+v+1)*n*b by positivity)
  linarith

/-- Rounding the short lag to a nearest multiple of n stays within
the coarse range produced by shortDigits. -/
theorem nearestShort (h C n τ N w e a v : ℤ)
    (hn : 0 < n) (hT : n ≤ n*τ*N) (hw : w ≤ n*τ*N) (hv : 0 ≤ v)
    (hh : 0 ≤ h) (hhi : h < C*n*τ*N+w)
    (hceil : (C+2)*τ*N ≤ e*a^2) :
    ∃ q : ℤ, 0 ≤ q ∧ q ≤ e*a^2+v ∧ -n ≤ 2*(h-n*q) ∧ 2*(h-n*q) ≤ n := by
  let q := (2*h+n)/(2*n)
  have hq : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  have he : (2*h+n)%(2*n) + 2*n*q = 2*h+n := Int.emod_add_ediv _ _
  have hlo := Int.emod_nonneg (2*h+n) (show 2*n ≠ 0 by omega)
  have hhi' := Int.emod_lt_of_pos (2*h+n) (show 0 < 2*n by omega)
  refine ⟨q,hq,?_,by linarith,by linarith⟩
  exact le_trans (show q ≤ (C+2)*τ*N by
    apply le_of_mul_le_mul_left _ hn
    linarith) (by omega)


/-- Finset version of the budget. The input is an interval cover by at
most 2N main and P*b auxiliary intervals, each of length D*n.
No disjointness and no a priori estimate on the ruler's size are required. -/
theorem coveredBudget (S I : Finset ℤ) (n N b P D d : ℕ) (Q C : ℝ)
    (hb : b ≤ N) (hi : I.card ≤ 2*N + P*b)
    (hcov : ∀ x ∈ S, ∃ a ∈ I, a ≤ x ∧ x < a+(D : ℤ)*n)
    (hfit : n*N^2 ≤ d)
    (hC : (((2+P)*D : ℕ) : ℝ)^2 ≤ C) (hQ : C*n ≤ Q) :
    (S.card : ℝ)^2 ≤ Q*d := by
  have hcard : S.card ≤ I.card*(D*n) := by
    apply countExceptions S I 1 (D*n) (by decide) (fun x _ => one_dvd x)
    simpa only [Nat.cast_mul,one_mul] using hcov
  have hsize : S.card ≤ (2+P)*D*n*N := by
    calc
      _ ≤ (2*N+P*b)*(D*n) := hcard.trans (Nat.mul_le_mul_right _ hi)
      _ ≤ (2*N+P*N)*(D*n) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)
      _ = (2+P)*D*n*N := by ring
  exact sampleBudget S.card n N d ((2+P)*D : ℕ) C Q
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hsize) (by exact_mod_cast hfit) hC hQ

/-! ### Directness of auxiliary labels before reflection -/

/-- All low offsets must fit one common interval of diameter below n.
Its lower endpoint may be negative, as at the right cap. -/
theorem lowUnique (n i j f g : ℤ) (hn : 0 < n)
    (lo : -n < f-g) (hi : f-g < n)
    (he : n*i+f = n*j+g) : i = j ∧ f = g := by
  have h : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hn.le
      linarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) hn.le
      linarith
  subst j
  exact ⟨rfl,by omega⟩

/-- Right-cap coarse labels, with τ-periodic high labels distinct
and r a digit from [0,B). The copy indices k,k' need not be bounded. -/
theorem rightUnique (τ B b ν μ r r' k k' : ℤ)
    (ht : 0 < τ) (hB : 0 < B) (hb : 0 < b)
    (hr : 0 ≤ r) (hr' : r < B) (hs : 0 ≤ r') (hs' : r' < B)
    (hmod : ν%τ = μ%τ → ν = μ)
    (he : ν-τ*r-(B*τ*b)*k = μ-τ*r'-(B*τ*b)*k') :
    ν = μ ∧ r = r' ∧ k = k' := by
  have hν : ν = μ := by
    apply hmod
    rw [show ν = μ+τ*(r-r'+B*b*(k-k')) by linarith, Int.add_mul_emod_self_left]
  have h : (B*b)*k+r = (B*b)*k'+r' := by
    apply mul_left_cancel₀ ht.ne'
    linarith
  have hbB : B ≤ B*b := by nlinarith
  obtain ⟨hk,heq⟩ := lowUnique (B*b) k k' r r' (by positivity) (by omega) (by omega) h
  exact ⟨hν,heq,hk⟩

/-- Directness of E_L+V_* from the short-difference condition. -/
theorem leftUnique (z τ i j ν μ : ℤ)
    (hz : 0 < z) (hi : 0 ≤ z*i) (hi' : z*i < τ)
    (hj : 0 ≤ z*j) (hj' : z*j < τ)
    (hshort : -τ < ν-μ → ν-μ < τ → -z < ν-μ ∧ ν-μ < z)
    (he : z*i+ν = z*j+μ) :
    i = j ∧ ν = μ := by
  have h := hshort (by omega) (by omega)
  exact lowUnique z i j ν μ hz h.1 h.2 he

/-- Reflection of an arbitrary direct sum is still direct. -/
theorem reflectedDirect (U V : Finset ℤ) (v : ℤ) (h : Direct U V) :
    Direct U (V.image fun x => v-x) := by
  intro a ha b hb x hx y hy e
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  exact h a ha b hb t ht s hs (by omega)



/-! ### A positive fraction of periods inside the protected interval -/

/-- One high residue per period suffices. In the manuscript take
o = 48*L+2*n, so the low digit has j=2 and the high label is
48 ≡ 6 (mod 21). The block of m = n/p selected residues fits into
[o,o+n). No assumption on the density of an input selected set is used. -/
theorem periodicFamily (n p m N : ℕ) (C w d T o : ℤ)
    (hp : 0 < p) (hn : n = p*m) (hC : 0 ≤ C) (hN : 8*(C+1) ≤ (N : ℤ))
    (hT : 0 < T) (hw : w ≤ T*N) (hd : T*(N : ℤ)^2 ≤ d)
    (ho : 0 ≤ o) (hu : o+n ≤ T) (hot : (p : ℤ) ∣ T) (hoo : (p : ℤ) ∣ o) :
    ∃ S : Finset ℤ, n*N^2 ≤ 8*p*S.card ∧
      ∀ h ∈ S, (p : ℤ) ∣ h ∧ C*N*T+w ≤ h ∧ 2*h ≤ d ∧
        ∃ i j : ℕ, j < m ∧ h = T*((C+1)*N+i)+o+(p : ℤ)*j := by
  let P := N^2/4
  let I := range P ×ˢ range m
  let f := fun x : ℕ × ℕ => T*((C+1)*(N : ℤ)+x.1)+o+(p : ℤ)*x.2
  have hn' : (n : ℤ) = (p : ℤ)*m := by exact_mod_cast hn
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have hrange (j : ℕ) (hj : j < m) : 0 ≤ o+(p : ℤ)*j ∧ o+(p : ℤ)*j < T := by
    have h := mul_lt_mul_of_pos_left (show (j : ℤ) < m by exact_mod_cast hj) hp'
    exact ⟨by positivity,by omega⟩
  have hf : Set.InjOn f ↑I := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    have hj := hrange j (mem_range.mp (mem_product.mp hij).2)
    have hl := hrange l (mem_range.mp (mem_product.mp hkl).2)
    dsimp only [f] at he
    rw [add_assoc, add_assoc (T*_) o] at he
    obtain ⟨hik,hjl⟩ := lowUnique T ((C+1)*N+i) ((C+1)*N+k)
      (o+(p : ℤ)*j) (o+(p : ℤ)*l) hT (by omega) (by omega) he
    have : (j : ℤ) = l := mul_left_cancel₀ hp'.ne' (by omega)
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hNP : 8 ≤ N := by omega
  have hpow : 8 ≤ N^2 := by nlinarith
  have hP : N^2 ≤ 8*P := by dsimp [P]; omega
  have hP' : 4*(P : ℤ) ≤ (N : ℤ)^2 := by
    exact_mod_cast (show 4*P ≤ N^2 by dsimp [P]; omega)
  refine ⟨I.image f,?_,?_⟩
  · rw [card_image_iff.mpr hf, show I.card = P*m by simp [I], hn]
    have := Nat.mul_le_mul_left (p*m) hP
    linarith
  · intro h hh
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hh
    have hi : (i : ℤ)+1 ≤ P := by
      have h : i < P := mem_range.mp (mem_product.mp hij).1
      omega
    have hj : j < m := mem_range.mp (mem_product.mp hij).2
    have hj' := hrange j hj
    dsimp only [f]
    refine ⟨dvd_add (dvd_add (dvd_mul_of_dvd_left hot _) hoo) (dvd_mul_right _ _),
      ?_, ?_, i, j, hj, rfl⟩
    · have := mul_nonneg hT.le (Int.natCast_nonneg i)
      linarith
    · have h1 := mul_le_mul_of_nonneg_right hN (Int.natCast_nonneg N)
      have h2 : 2*((C+1)*N+i+1) ≤ (N : ℤ)^2 := by
        linarith [sq_nonneg (N : ℤ)]
      have := mul_le_mul_of_nonneg_left h2 hT.le
      linarith


/-- A concrete subfamily of (10), after all covered exceptional lags
are removed. L and T are the actual high-template scales. A and D
bound the number and width of the covering intervals and K is the
fixed dimension factor furnished by uniformN. In particular the final
constant 2*K*A is independent of p. -/
theorem cleanSelected (I : Finset ℤ) (n p m N A D b K : ℕ) (z C w d L T : ℤ)
    (hp : 0 < p) (hn : n = p*m) (hnp : 0 < n) (hz : 12 ≤ z)
    (hL : L = 5*z*n) (hT : T = L*(5*z*21))
    (hC : 0 ≤ C) (hN : 8*(C+1) ≤ (N : ℤ)) (hw : w ≤ T*N)
    (hd : T*(N : ℤ)^2 ≤ d) (hd' : d ≤ (K : ℤ)*n*(N : ℤ)^2)
    (hA : 8 ≤ A) (hi : I.card ≤ A*N*b) (hcut : 2*A^2*D*b ≤ N) :
    ∃ S : Finset ℤ, d ≤ 2*(K : ℤ)*A*p*S.card ∧
      ∀ h ∈ S, (p : ℤ) ∣ h ∧ C*N*T+w ≤ h ∧ 2*h ≤ d ∧
        (∃ l a : ℤ, h = T*l+L*48+a ∧ (p : ℤ) ∣ a ∧
          2*(n : ℤ) ≤ a ∧ a < 3*(n : ℤ)) ∧
        ∀ x ∈ I, h < x ∨ x+(D : ℤ)*n ≤ h := by
  have hn' : (n : ℤ) = (p : ℤ)*m := by exact_mod_cast hn
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have hn'' : 0 < (n : ℤ) := by exact_mod_cast hnp
  have hdv : (p : ℤ) ∣ n := ⟨m, hn'⟩
  have hdL : (p : ℤ) ∣ L := by rw [hL]; exact dvd_mul_of_dvd_right hdv _
  have hdT : (p : ℤ) ∣ T := by rw [hT]; exact dvd_mul_of_dvd_left hdL _
  have hLL : (n : ℤ) ≤ L := by rw [hL]; nlinarith
  have hTT : 100*L ≤ T := by rw [hT]; nlinarith
  have hdo : (p : ℤ) ∣ (48*L+2*(n : ℤ)) :=
    dvd_add (dvd_mul_of_dvd_right hdL _) (dvd_mul_of_dvd_right hdv _)
  obtain ⟨S,hs,hsel⟩ := periodicFamily n p m N C w d T (48*L+2*n) hp hn hC hN
    (by omega) hw hd (by omega) (by omega) hdT hdo
  have hs' : n*N^2 ≤ A*p*S.card :=
    hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))
  let clean := S.filter fun h => ¬ ∃ x ∈ I, x ≤ h ∧ h < x+(D : ℤ)*n
  have hclean : n*N^2 ≤ 2*A*p*clean.card :=
    retainSelected S I n p N A D b m hp hn (fun h hh => (hsel h hh).1) hi hs' hcut
  refine ⟨clean,?_,?_⟩
  · have hb : (n : ℤ)*(N : ℤ)^2 ≤ 2*(A : ℤ)*p*clean.card := by exact_mod_cast hclean
    have := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg K)
    linarith
  · intro h hh
    obtain ⟨hs,he⟩ := mem_filter.mp hh
    obtain ⟨hm,hl,hu,i,j,hj,e⟩ := hsel h hs
    refine ⟨hm,hl,hu,⟨(C+1)*N+i,2*(n : ℤ)+(p : ℤ)*j,by linarith,
      dvd_add (dvd_mul_of_dvd_right hdv _) (dvd_mul_right _ _),?_,?_⟩,?_⟩
    · exact le_add_of_nonneg_right (by positivity)
    · have := mul_lt_mul_of_pos_left (show (j : ℤ) < m by exact_mod_cast hj) hp'
      omega
    · intro x hx
      by_contra! hbad
      exact he ⟨x,hx,hbad.1,hbad.2⟩


#print axioms chooseN
#print axioms margins
#print axioms choosePhase
#print axioms separateLate
#print axioms mainRightPhase
#print axioms capDigits
#print axioms capsInject
#print axioms terminalPairs
#print axioms countExceptions
#print axioms retainSelected
#print axioms shortBase
#print axioms smallRuler
#print axioms shortDigits
#print axioms sampleBudget
#print axioms gridFloor
#print axioms gapBudget
#print axioms maBudget
#print axioms uniformN
#print axioms sqrtSlack
#print axioms phaseSlack
#print axioms ceilCopies
#print axioms ceilSqrt
#print axioms shortOverhang
#print axioms nearestShort
#print axioms coveredBudget
#print axioms lowUnique
#print axioms rightUnique
#print axioms leftUnique
#print axioms reflectedDirect
#print axioms periodicFamily
#print axioms cleanSelected

end PlacementV4
