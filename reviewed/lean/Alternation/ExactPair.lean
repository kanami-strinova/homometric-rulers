import ProductRuler
open Finset
namespace Ranking.Rulers
variable {U V : R} {a b : ℤ}
lemma flip_inj (b : ℤ) : Function.Injective (fun v : ℤ => b-v) := by
  intro x y e; dsimp at e; omega

lemma flip_complete (hv : complete V b) : complete (flip V b) b := by
  refine ⟨hv.1,?_,?_⟩
  · intro t ht
    obtain ⟨v,h,rfl⟩ := mem_image.mp ht
    have := hv.2.1 v h
    omega
  · intro t lo hi
    obtain ⟨v,mv,z,mz,e⟩ := hv.2.2 t lo hi
    exact ⟨_,mem_image.mpr ⟨z,mz,rfl⟩,_,mem_image.mpr ⟨v,mv,rfl⟩,by omega⟩

lemma flip_mult (V : R) (b t : ℤ) : mult (flip V b) t = mult V t := by
  simp only [mult,flip,sum_image (flip_inj b).injOn]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show b-i-(b-j)=j-i by omega]

lemma count (h : bounded U a) (V : R) {x : ℤ} (lo : -a ≤ x) (hi : x ≤ a) (y : ℤ) :
    mult (prod U V a) (x+(2*a+1)*y) = mult U x * mult V y := by
  simp only [mult,prod,sum_image (inj h V),sum_product,difference,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w hw => sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  have p := h u hu
  have q := h w hw
  simp only [noCarry (x:=w-u) (y:=z-v) (y':=y) (by omega) (by omega) lo hi]
  by_cases h₁ : w-u = x <;> by_cases h₂ : z-v = y <;> simp [h₁,h₂]

theorem homometry (hu : complete U a) (hv : complete V b) :
    let A := prod U V a
    let B := prod U (flip V b) a
    let d := a+(2*a+1)*b
    complete A d ∧ complete B d ∧ A.card = U.card*V.card ∧
      B.card = U.card*V.card ∧ ∀ t, mult A t = mult B t := by
  refine ⟨product_complete hu hv, product_complete hu (flip_complete hv),
    product_card hu.2.1 V,?_,?_⟩
  · dsimp only
    rw [product_card hu.2.1,flip,card_image_of_injective _ (flip_inj b)]
  · intro t
    obtain ⟨x,y,hx,kx,e⟩ := carry hu.1 t
    rw [e,count hu.2.1 _ hx kx,count hu.2.1 _ hx kx,flip_mult]

#print axioms count
#print axioms homometry
end Ranking.Rulers
