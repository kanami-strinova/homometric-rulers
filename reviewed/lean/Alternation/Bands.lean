import ExactPair
open Finset
namespace Ranking.Rulers
variable {U V : R} {a b : ℤ}

/-- A stripe has exactly the ordered pairs of two prescribed blocks
with the given offset. I contains the allowed left offsets. -/
def stripe (U : R) (x w t : ℤ) (I : R) :=
  ∀ u v : ℤ, (u ∈ U ∧ v ∈ U ∧ v-u=w-x+t) ↔
    ∃ i ∈ I, u=x+i ∧ v=w+i+t

def uniqueLag (V : R) (y z : ℤ) :=
  ∀ u v : ℤ, (u ∈ V ∧ v ∈ V ∧ v-u=z-y) ↔ u=y ∧ v=z

theorem stripe_lift {x w y z t : ℤ} {I : R}
    (hu : bounded U a) (lo : -a ≤ w-x+t) (hi : w-x+t ≤ a)
    (hu' : stripe U x w t I) (hv : uniqueLag V y z) :
    stripe (prod U V a) (pack a (x,y)) (pack a (w,z)) t I := by
  intro l r
  rw [difference,show w-x+(2*a+1)*(z-y)+t = w-x+t+(2*a+1)*(z-y) by ring]
  constructor
  · rintro ⟨ml,mr,e⟩
    obtain ⟨⟨p,q⟩,mp,rfl⟩ := mem_image.mp ml
    obtain ⟨⟨s,d⟩,ms,rfl⟩ := mem_image.mp mr
    rw [difference] at e
    obtain ⟨pu,qv⟩ := mem_product.mp mp
    obtain ⟨su,dv⟩ := mem_product.mp ms
    have ph := hu _ pu
    have sh := hu _ su
    have eq := (noCarry (by omega) (by omega) lo hi).mp e
    obtain ⟨rfl,rfl⟩ := (hv _ _).mp ⟨qv,dv,eq.2⟩
    obtain ⟨i,mi,rfl,rfl⟩ := (hu' _ _).mp ⟨pu,su,eq.1⟩
    exact ⟨i,mi,by unfold pack;ring,by unfold pack;ring⟩
  · rintro ⟨i,mi,rfl,rfl⟩
    have low := (hu' _ _).mpr ⟨i,mi,rfl,rfl⟩
    have high := (hv _ _).mpr ⟨rfl,rfl⟩
    exact ⟨mem_image.mpr ⟨(x+i,y),mem_product.mpr ⟨low.1,high.1⟩,by unfold pack;ring⟩,
      mem_image.mpr ⟨(w+i+t,z),mem_product.mpr ⟨low.2.1,high.2.1⟩,by unfold pack;ring⟩,
      by unfold pack;ring⟩

theorem mirror_unique {y z : ℤ} (hv : uniqueLag V y z) (b : ℤ) :
    uniqueLag (flip V b) (b-z) (b-y) := by
  intro u v
  constructor
  · rintro ⟨mu,mv,e⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp mv
    have h := (hv q p).mp ⟨hq,hp,by omega⟩
    omega
  · rintro ⟨rfl,rfl⟩
    have h := (hv _ _).mpr ⟨rfl,rfl⟩
    exact ⟨mem_image.mpr ⟨z,h.2.1,rfl⟩,mem_image.mpr ⟨y,h.1,rfl⟩,rfl⟩

#print axioms stripe_lift
#print axioms mirror_unique
end Ranking.Rulers
