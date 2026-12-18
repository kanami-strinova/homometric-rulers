import LargeFiber
open Finset
namespace LinearCode
abbrev Mat (k r : ℕ) := Cols k r × (Fin r → Vec k r)
variable {k r : ℕ}

def act (A : Mat k r) (p : Vec k r) := ev A.1 p.1 + ev A.2 p.2
lemma additive (A : Mat k r) (p q : Vec k r) :
    act A (p+q) = act A p + act A q := by
  simp only [act, Prod.fst_add, Prod.snd_add,add_ev doubleV]
  ac_rfl
lemma faithful : Function.Injective (act (k:=k) (r:=r)) := by
  intro a b e
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [act] using congrFun e (unitBit i,0)
  · simpa [act] using congrFun e (0,unitBit i)

abbrev Noise (k r : ℕ) :=
  {A : Mat k r // (univ.filter fun p => act A p = 0).card = 2^r}

lemma compose (C : Cols k r) (f : Fin r → X k) (y : X r) :
    ev (fun i => ev C (f i)) y = ev C (ev f y) := by
  have h (s : Finset (Fin r)) :
      (∑ i ∈ s, if y i = 0 then 0 else ev C (f i)) =
      ev C (∑ i ∈ s, if y i = 0 then 0 else f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,ih,add_ev doubleV]
      split <;> simp
  exact h univ

abbrev Graph (k r : ℕ) := {C : Cols k r // full C} × (Fin r → X k)
def graph (g : Graph k r) : Mat k r := (g.1.val,fun i => ev g.1.val (g.2 i))
lemma graph_ker (g : Graph k r) :
    (univ.filter fun p => act (graph g) p = 0).card = 2^r := by
  let p : X r → Vec k r := fun y => (ev g.2 y,y)
  have hs : (univ.filter fun v => act (graph g) v = 0) = univ.image p := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_univ,true_and,act,graph,compose,mem_image]
    constructor
    · intro he
      have e := inj_col g.1.property (add_right_cancel (he.trans
        (doubleV (ev g.1.val (ev g.2 y))).symm))
      exact ⟨y,Prod.ext e.symm rfl⟩
    · rintro ⟨t,e⟩
      have e₁ : ev g.2 t = x := congrArg Prod.fst e
      have e₂ : t = y := congrArg Prod.snd e
      rw [←e₁,←e₂,doubleV]
  rw [hs,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_univ,sizeX]

lemma graph_injective : Function.Injective (graph (k:=k) (r:=r)) := by
  rintro ⟨c,f⟩ ⟨d,g⟩ h
  have e : c = d := Subtype.ext (congrArg Prod.fst h)
  subst d
  have t : (fun i => ev c.val (f i)) = (fun i => ev c.val (g i)) := congrArg Prod.snd h
  exact Prod.ext rfl (funext fun i => inj_col c.property (congrFun t i))

lemma size_mat (k r : ℕ) : Fintype.card (Mat k r) = 2^((k+r)*(k+r)) := by
  simp only [Mat,Cols,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,sizeVec, show Fintype.card Bit = 2 by decide]
  rw [←pow_add,←pow_add,←pow_mul]

theorem rank_count (k r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (Mat k r) ≤ 2^(r*r+1) * Fintype.card (Noise k r) := by
  let f : Graph k r → Noise k r := fun g => ⟨graph g,graph_ker g⟩
  have lower := Fintype.card_le_of_injective f
    (fun _ _ e => graph_injective (congrArg Subtype.val e))
  refine le_trans ?_ (Nat.mul_le_mul_left _ lower)
  rw [Fintype.card_prod, Fintype.card_prod]
  have h := many_injective k r hr
  have he : Fintype.card (Fin r → Vec k r) = 2^(r*r)*Fintype.card (Fin r → X k) := by
    simp only [Fintype.card_fun,Fintype.card_fin,sizeVec,sizeX,show Fintype.card Bit = 2 by decide,←pow_mul,←pow_add]
    congr 1
    ring
  rw [he,pow_succ]
  exact (Nat.mul_le_mul_right _ h).trans (by apply le_of_eq;ring)
#print axioms rank_count
#print axioms graph_ker
end LinearCode
