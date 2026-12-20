import PrefixPresent
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Prefix
open Bridge Nec
variable {n k r : ℕ} {V I J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {W : J → V → V → ℤ} {z : J → ℤ}

variable [Fintype I] [DecidableEq I]
def agreeOn (S : Finset I) (G H : V → V → ℤ) (f g : I → V) :=
  ∀ i ∈ S, ∀ l ∈ S, (f i = f l ↔ g i = g l) ∧ G (f i) (f l) = H (g i) (g l)

omit [Fintype I] [Fintype V] [DecidableEq V] in
lemma joined (S : Finset I) (e e' : Fin n → V)
    (he : Function.Injective e) (he' : Function.Injective e')
    {G H : V → V → ℤ} (pull : pullback G e = pullback H e')
    (a : (↥S → Fin n) × (I → V)) :
    agreeOn S G H (val S n (e,a)) (val S n (e',a)) := by
  intro i hi l hl
  simp only [val,dif_pos hi,dif_pos hl,he.eq_iff,he'.eq_iff,iff_self,true_and]
  exact congrFun (congrFun pull (a.1 ⟨i,hi⟩)) (a.1 ⟨l,hl⟩)

theorem transfer (h : Profile n W z) (room : n ≤ Fintype.card V)
    (S : Finset I) (small : S.card ≤ n)
    (X : J → (I → V) → ℤ)
    (agree : ∀ j l f g, agreeOn S (W j) (W l) f g → X j f = X l g) :
    (∑ j, z j * ∑ f, X j f) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  have zero : (∑ _ : I → V, (0:ℤ)) = 0 := by simp
  rw [←zero]
  apply cancel_repeats (chart S n V) (val S n) (covers S small room)
  intro k
  simp only [ite_self,sum_const_zero]
  rw [←sum_filter,sum_comm]
  simp only [←mul_sum,sum_filter,chart,sum_product]
  refine pass_embeddings h _ ?_
  intro j l e e' hi hi' pull
  refine sum_congr rfl fun a _ => ?_
  have t := joined S e e' hi hi' pull a
  have v := mult_same (S:=S) n _ _ (fun u hu v hv => (t u hu v hv).1)
  unfold chart at v
  simp only [v,agree _ _ _ _ t]

theorem smaller_T (h : Profile k W z) (room : k ≤ Fintype.card V)
    (size : n ≤ k) (A : Pattern n) :
    (∑ j, z j * ∑ f, term A (W j) f) = 0 := by
  refine transfer h room (univ : Finset (Fin n)) (by simpa using size) (fun j => term A (W j)) ?_
  intro j l f g hfg
  refine prod_congr rfl fun i hi => prod_congr rfl fun t ht => ?_
  rw [(hfg i hi t ht).2]

#print axioms transfer
#print axioms smaller_T
end SRGAudit.Plant.Prefix
