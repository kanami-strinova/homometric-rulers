import Blueprint
open Finset DirectPair Digits Lower
noncomputable section
namespace Pack

variable {n d D M : ℕ} {R S : Finset (Filler.Coord D)} {V X Y A : Finset ℤ}
  {mask : Finset ℕ}
variable (p : Plan n d)

def atPos (s : Bool) (i : ℤ) : ℤ := if s then
    p.Y+T n*(4000*(p.N:ℤ)+p.N*i) else p.Y+T n*2000*i
def step (s : Bool) : ℤ := if s then T n*p.N else T n*2000
def pos (s : Bool) : Finset ℤ := (Margins.seg p.N).image (atPos p s)
def body (X Y : Finset ℤ) := add (pos p false) X ∪ add (pos p true) Y
def allU (X Y A : Finset ℤ) := body p X Y ∪ A

include p in
lemma tp : 0 < T n := by
  unfold T
  have := p.hn
  omega

lemma y0 : 0 ≤ p.Y := by
  have h := p.origin
  have t : 0 ≤ U0 n p.a := by unfold U0; positivity
  have u : 0 ≤ g n p.b := by unfold g T; positivity
  omega

lemma dist (s : Bool) (i j : ℤ) :
    atPos p s j - atPos p s i = step p s * (j-i) := by
  cases s <;> simp only [atPos,step,Bool.false_eq_true,↓reduceIte] <;> ring

lemma step_big (s : Bool) : w n < step p s := by
  have pt : 0 < T n := by unfold T; have := p.hn; omega
  have big : (100000:ℤ) ≤ p.N := by exact_mod_cast p.large
  have h := mul_le_mul_of_nonneg_left big pt.le
  cases s <;> simp [step,w] <;> linarith

lemma gap (s : Bool) {i j : ℤ} (h : i < j) :
    atPos p s i + w n < atPos p s j := by
  have a := step_big p s
  have b : 0 ≤ w n := by unfold w T; positivity
  have m := mul_le_mul_of_nonneg_left (show 1 ≤ j-i by omega) (show 0 ≤ step p s by omega)
  have e := dist p s i j
  omega

lemma loc (s : Bool) {i : ℤ} (hi : 0 ≤ i) : p.Y ≤ atPos p s i := by
  have t : 0 < T n := by unfold T; have := p.hn; omega
  cases s <;> simp [atPos] <;> positivity

lemma cross_gap {i j : ℤ} (hi : i < p.N) (hj : 0 ≤ j) :
    atPos p false i + w n < atPos p true j := by
  have a : 0 < T n := by unfold T; have := p.hn; omega
  have b := mul_nonneg (Int.natCast_nonneg p.N) hj
  have c := mul_lt_mul_of_pos_left
    (show 2000*i+400 < 4000*(p.N:ℤ)+p.N*j by omega) a
  simp [atPos,w]
  linarith

lemma far {s : Bool} {i x : ℤ} (il : 0 ≤ i) (iu : i < p.N)
    (xl : atPos p s i ≤ x) (xu : x ≤ atPos p s i + w n) :
    (0 ≤ x ∧ x < E n d) ∧ ∀ {y k : ℤ}, 0 ≤ k → k < p.ℓ →
      E n d-500*T n+1-g n p.b*k ≤ y → y ≤ E n d+v n-g n p.b*k → x ≠ y := by
  have main : x ≤ p.Y+T n*2000*i+w n ∨ (p.Y+T n*(4000*(p.N:ℤ)+p.N*i) ≤ x ∧
       x ≤ p.Y+T n*(4000*(p.N:ℤ)+p.N*i)+w n) := by
    cases s
    · exact Or.inl xu
    exact Or.inr ⟨xl,xu⟩
  have t : 0 < T n := by unfold T; have := p.hn; omega
  have v0 : 0 ≤ v n := by unfold v; positivity
  have u := p.phase i x 0 (E n d) il iu le_rfl p.lpos (by rw [mul_zero]; omega)
    (by rw [mul_zero]; omega) main
  refine ⟨⟨(y0 p).trans ((loc p s il).trans xl),u.1⟩,?_⟩
  intro y k kl ku yl yu
  have a := (p.phase i x k y il iu kl ku yl yu main).2
  omega

def part (X Y : Finset ℤ) (s : Bool) := if s then Y else X
def Hit (X Y V : Finset ℤ) (s : Bool) (z : ℤ) : Prop :=
  ∃ i : ℤ, 0 ≤ i ∧ i < p.N ∧ z - atPos p s i ∈ add (part X Y s) V

variable {p}
lemma copy_mem {s : Bool} {z : ℤ} (h : z ∈ add (add (pos p s) X) V) :
    ∃ i : ℤ, 0 ≤ i ∧ i < p.N ∧ z - atPos p s i ∈ add X V := by
  obtain ⟨x,hx,v',hv,rfl⟩ := mem_add.mp h
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_add.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact ⟨i,(Margins.mem_seg.mp hi).1,(Margins.mem_seg.mp hi).2,by
    rw [show atPos p s i+u+v'-atPos p s i=u+v' by ring]; exact put hu hv⟩

lemma union_mem {z : ℤ} (h : z ∈ add (X ∪ Y) V) : z ∈ add X V ∨ z ∈ add Y V := by
  obtain ⟨x,hx,b,hb,rfl⟩ := mem_add.mp h
  rcases mem_union.mp hx with hx|hx
  · exact Or.inl (put hx hb)
  exact Or.inr (put hx hb)

lemma classify {z : ℤ} (h : z ∈ add (allU p X Y A) V) :
    Hit p X Y V false z ∨ Hit p X Y V true z ∨ z ∈ add A V := by
  rcases union_mem h with h|h
  · rcases union_mem h with h|h
    · exact Or.inl (copy_mem h)
    exact Or.inr (Or.inl (copy_mem h))
  exact Or.inr (Or.inr h)

lemma limits (ti : Tile M D n R S V X Y) {s : Bool} {z i : ℤ}
    (hz : z-atPos p s i ∈ add (part X Y s) V) :
    atPos p s i ≤ z ∧ z ≤ atPos p s i+w n := by
  have h : ∀ x ∈ add (part X Y s) V, 0 ≤ x ∧ x ≤ w n := by
    cases s
    · exact ti.bx
    exact ti.by'
  have := h _ hz
  omega

lemma not_aux (ap : AuxiliaryPieces D n d p mask V A) {s : Bool} {i x : ℤ}
    (il : 0 ≤ i) (iu : i < p.N) (xl : atPos p s i ≤ x) (xu : x ≤ atPos p s i+w n)
    (h : x ∈ add A V) : False := by
  rcases ap.outside _ h with h'|⟨k,kl,ku,yl,yu⟩
  · exact (not_lt.mpr ((loc p s il).trans xl)) h'
  exact (far p il iu xl xu).2 kl ku yl yu rfl

lemma pin (ti : Tile M D n R S V X Y) (ap : AuxiliaryPieces D n d p mask V A)
    {s : Bool} {i x : ℤ} (il : 0 ≤ i) (iu : i < p.N)
    (xl : atPos p s i ≤ x) (xu : x ≤ atPos p s i+w n) (h : x ∈ add (allU p X Y A) V) :
    x-atPos p s i ∈ add (part X Y s) V := by
  have u (r : Bool) (hh : Hit p X Y V r x) : x-atPos p s i ∈ add (part X Y s) V := by
    obtain ⟨j,jl,ju,hj⟩ := hh
    obtain ⟨lo,up⟩ := limits ti hj
    have eq : r=s := by
      cases r <;> cases s
      · rfl
      · have := cross_gap p ju il; omega
      · have := cross_gap p iu jl; omega
      · rfl
    subst r
    rcases lt_trichotomy i j with lt|eq|gt
    · have := gap p s lt; omega
    · rw [eq]; exact hj
    · have := gap p s gt; omega
  rcases classify h with a|a|a
  · exact u _ a
  · exact u _ a
  exact (not_aux ap il iu xl xu a).elim

#print axioms pin
end Pack
