import Margins

open Finset PlacementV4 DirectPair
namespace Margins

variable {D n d : ℕ} {J : Finset ℤ} {F : ℤ → Finset ℤ} {W : Finset ℕ}

def shortSet (n : ℕ) (a v : ℤ) (B : Finset ℤ) (W : Finset ℕ) : Finset ℤ :=
  digits n (shortGroups a v B) (fun _ => asInts W)

theorem shortSector (a v C τ N w Y : ℤ)
    (hd : 7 ≤ D) (hn : 100*D ≤ n)
    (ha : 0 < a) (hv : Span J v)
    (mask : BudgetMask.Auxiliary D n W)
    (letters : ∀ j ∈ J, F j = Filler.F D ∨ F j = Filler.G)
    (hT : (n:ℤ) ≤ n*τ*N) (hw : w ≤ (n:ℤ)*τ*N)
    (hceil : (C+2)*τ*N ≤ (2*v+1)*a^2) :
    ∃ B : Finset ℤ,
      let U := (shortSet n a v B W).image (fun x => Y+x)
      let V := digits n J F
      Direct U V ∧ ∀ A : Finset ℤ, add U V ⊆ A →
      ∀ h : ℕ, (h:ℤ)<C*n*τ*N+w → n ≤ cost*(Lower.bin A h).card := by
  obtain ⟨B,bd,cov⟩ := short_groups ha hv
  let U := (shortSet n a v B W).image (fun x => Y+x)
  let V := digits n J F
  have low := mask_low mask (by omega) (by omega) letters
  refine ⟨B,direct_translate Y (low.lift bd),?_⟩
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
  exact short hd hn mask (letters j hj) (letters l hl)
    (fiber i hi j hj) (fiber k hk l hl) (by linarith) (by linarith)

#print axioms shortSector

/-- Integer indices 0 through m-1. -/
def seg (m : ℤ) := asInts (range m.toNat)

lemma mem_seg {i m : ℤ} : i ∈ seg m ↔ 0 ≤ i ∧ i < m := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    omega
  · intro h
    exact mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩

def leftSet (n : ℕ) (z H B T b : ℤ) (W : Finset ℕ) :=
  add (scaled (B*T) (seg b)) (digits n (scaled z (seg H)) (fun _ => asInts W))

def rightSet (n : ℕ) (E τ B b ℓ : ℤ) (W : Finset ℕ) :=
  (digits n (rightIndex τ B b (seg B) (seg ℓ)) (fun _ => rev (asInts W) 0)).image
    (fun x => E+x)

/-- Both cap sets are direct with the common factor. Only the two
extreme groups of V are used to count pairs. -/
theorem longSector {E v z H B b ℓ T g : ℤ}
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
      ∀ h : ℕ, h < d → (d:ℤ)-1-h < ℓ*g → min n (d-h) ≤ cost*(Lower.bin A h).card := by
  have low := mask_low mask (by omega) (by omega) letters
  have htau := mul_pos hz hH
  have indices : ∀ i ∈ seg H, 0 ≤ z*i ∧ z*i < z*H := by
    intro i hi
    have := mem_seg.mp hi
    exact ⟨mul_nonneg hz.le this.1,mul_lt_mul_of_pos_left this.2 hz⟩
  refine ⟨low.left (z*H) z (B*T) v (seg H) (seg b) hz indices close hv (by rw [← ht]; exact hs) htau,
    low.right E (z*H) B b (seg B) (seg ℓ) htau hB hb (fun _ hi => mem_seg.mp hi) labels,?_⟩
  intro A ls rs h hh hr
  refine long_blocks mask (by omega) hh he hz hH hb hB ht hg hr ?_ ?_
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

#print axioms longSector
end Margins
