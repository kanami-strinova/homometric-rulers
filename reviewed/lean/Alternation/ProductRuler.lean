import Schedule
import Mathlib.Data.Finset.Prod
open Finset
namespace Ranking.Rulers
abbrev R := Finset ℤ
def bounded (U : R) (a : ℤ) := ∀ u ∈ U, 0 ≤ u ∧ u ≤ a
def complete (U : R) (a : ℤ) :=
  0 ≤ a ∧ bounded U a ∧ ∀ t : ℤ, -a ≤ t → t ≤ a → ∃ u ∈ U, ∃ v ∈ U, v-u=t
def pack (a : ℤ) (p : ℤ × ℤ) := p.1 + (2*a+1)*p.2
def prod (U V : R) (a : ℤ) := (U ×ˢ V).image (pack a)
def flip (V : R) (b : ℤ) := V.image (fun v => b-v)
def mult (U : R) (z : ℤ) : ℕ := ∑ x ∈ U, ∑ y ∈ U, if y-x=z then 1 else 0

variable {U V : R} {a b : ℤ}

lemma noCarry {x x' y y' : ℤ} (lo : -a ≤ x) (hi : x ≤ a)
    (lo' : -a ≤ x') (hi' : x' ≤ a) :
    x+(2*a+1)*y = x'+(2*a+1)*y' ↔ x=x' ∧ y=y' := by
  constructor
  · intro h
    have pos : 0 < 2*a+1 := by omega
    have ey : y = y' := by
      rcases lt_trichotomy y y' with l|e|g
      · linarith [mul_le_mul_of_nonneg_left (show y+1 ≤ y' by omega) pos.le]
      · exact e
      · linarith [mul_le_mul_of_nonneg_left (show y'+1 ≤ y by omega) pos.le]
    subst y'
    exact ⟨add_right_cancel h,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma inj (h : bounded U a) (V : R) : Set.InjOn (pack a) ↑(U ×ˢ V) := by
  rintro ⟨u,v⟩ hx ⟨w,z⟩ hy he
  have x := h u (mem_product.mp hx).1
  have y := h w (mem_product.mp hy).1
  have t := (noCarry (a:=a) (x:=u) (x':=w) (y:=v) (y':=z)
      (by omega) x.2 (by omega) y.2).mp he
  exact Prod.ext t.1 t.2

theorem product_card (h : bounded U a) (V : R) :
    (prod U V a).card = U.card*V.card := by
  rw [prod,card_image_of_injOn (inj h V),card_product]

theorem carry (ha : 0 ≤ a) (t : ℤ) :
    ∃ x y, -a ≤ x ∧ x ≤ a ∧ t = x+(2*a+1)*y := by
  have hp : 0 < 2*a+1 := by omega
  have h := Int.emod_add_ediv (t+a) (2*a+1)
  have lo := Int.emod_nonneg (t+a) hp.ne'
  have hi := Int.emod_lt_of_pos (t+a) hp
  exact ⟨(t+a)%(2*a+1)-a,(t+a)/(2*a+1),by omega,by omega,by omega⟩

lemma difference (u v w z a : ℤ) :
    pack a (w,z) - pack a (u,v) = w-u+(2*a+1)*(z-v) := by unfold pack; ring

theorem product_complete (hu : complete U a) (hv : complete V b) :
    complete (prod U V a) (a+(2*a+1)*b) := by
  have ha := hu.1
  have hb := hv.1
  have hp : 0 < 2*a+1 := by omega
  refine ⟨add_nonneg ha (mul_nonneg hp.le hb),?_,?_⟩
  · intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    have hx := hu.2.1 x (mem_product.mp h).1
    have hy := hv.2.1 y (mem_product.mp h).2
    exact ⟨add_nonneg hx.1 (mul_nonneg hp.le hy.1),
      add_le_add hx.2 (mul_le_mul_of_nonneg_left hy.2 hp.le)⟩
  intro t lo hi
  obtain ⟨x,y,hx,kx,eq⟩ := carry ha t
  have hy : -b ≤ y := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_left (show y+1 ≤ -b by omega) hp.le]
  have ky : y ≤ b := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_left (show b+1 ≤ y by omega) hp.le]
  obtain ⟨u,mu,w,mw,e⟩ := hu.2.2 x hx kx
  obtain ⟨v,mv,z,mz,f⟩ := hv.2.2 y hy ky
  exact ⟨_,mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mu,mv⟩,rfl⟩,
    _,mem_image.mpr ⟨(w,z),mem_product.mpr ⟨mw,mz⟩,rfl⟩,
    by rw [difference,e,f,eq]⟩

#print axioms product_complete
end Ranking.Rulers
