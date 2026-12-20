import WickInverse
import Mathlib.Data.Fintype.Perm
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
variable {I : Type} {j : ℕ}
abbrev Word (I : Type) (j : ℕ) := Fin j → I
def hist (w : Word I j) : Idx I := fun i => Fintype.card {k // w k=i}

abbrev Blocks (a : Idx I) := Σ i : I, Fin (a i)
abbrev Tags (a : Idx I) (w : Word I j) := ∀ i, {k // w k=i} ≃ Fin (a i)

def labelWord (a : Idx I) : (Σ w : Word I j, Tags a w) → (Fin j ≃ Blocks a)
  | ⟨w,t⟩ => (Equiv.sigmaFiberEquiv w).symm.trans (Equiv.sigmaCongrRight t)

lemma label_apply (a : Idx I) (w : Word I j) (t : Tags a w) (k : Fin j) :
    labelWord a ⟨w,t⟩ k = ⟨w k,t (w k) ⟨k,rfl⟩⟩ := rfl

lemma label_inj (a : Idx I) : Function.Injective (labelWord (j:=j) a) := by
  rintro ⟨w,t⟩ ⟨v,u⟩ eq
  have e : w = v := funext fun k => congrArg Sigma.fst (Equiv.congr_fun eq k)
  subst v
  congr 1
  funext i
  ext ⟨k,hk⟩
  subst i
  exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj (show
    (⟨w k,t (w k) ⟨k,rfl⟩⟩ : Blocks a) = ⟨w k,u (w k) ⟨k,rfl⟩⟩ from
      Equiv.congr_fun eq k)).2)

def fiberBlock (a : Idx I) (i : I) :
    {v : Blocks a // v.1 = i} ≃ Fin (a i) where
  toFun v := v.2 ▸ v.1.2
  invFun x := ⟨⟨i,x⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,x⟩,e⟩;change j=i at e;subst j;rfl
  right_inv := by intro x;rfl

lemma label_surj (a : Idx I) : Function.Surjective (labelWord (j:=j) a) := by
  intro e
  let w : Word I j := fun k => (e k).1
  let t : Tags a w := fun i =>
    (Equiv.subtypeEquiv e (p := fun k => w k=i) (q := fun v => v.1=i)
      (fun _ => Iff.rfl)).trans (fiberBlock a i)
  exact ⟨⟨w,t⟩,by apply Equiv.ext; intro k; rfl⟩

variable [Fintype I]
lemma hist_degree (w : Word I j) : degree (hist w) = j := by
  simpa [degree,hist] using (Fintype.card_congr (Equiv.sigmaFiberEquiv w))

lemma word_prod (w : Word I j) (h : I → ℝ) :
    (∏ k, h (w k)) = mon (hist w) h := by
  rw [← Fintype.prod_fiberwise w]
  apply prod_congr rfl
  intro i _
  have e (k : {k // w k=i}) : h (w k) = h i := by rw [k.property]
  simp only [e,prod_const,card_univ,hist]

lemma tag_card (w : Word I j) (a : Idx I) :
    Fintype.card (Tags a w) = if hist w = a then ∏ i, (a i).factorial else 0 := by
  by_cases eq : hist w = a
  · rw [if_pos eq,Fintype.card_pi]
    refine prod_congr rfl fun i _ => ?_
    have he : Fintype.card {k // w k = i} = a i := congrFun eq i
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (he.trans (Fintype.card_fin _).symm)),he]
  · rw [if_neg eq,Fintype.card_eq_zero_iff]
    refine ⟨fun F => eq ?_⟩
    exact funext fun i => (Fintype.card_congr (F i)).trans (Fintype.card_fin _)

theorem word_count (a : Idx I) (h : degree a = j) :
    (Fintype.card {w : Word I j // hist w = a} : ℝ) * fac a = j.factorial := by
  have card : Fintype.card (Blocks a) = j := by
    simpa [Blocks,degree] using h
  let t := Equiv.ofBijective (labelWord (j:=j) a) ⟨label_inj a,label_surj a⟩
  have p := Fintype.card_congr t
  rw [Fintype.card_sigma,Fintype.card_equiv
    (Fintype.equivOfCardEq ((Fintype.card_fin j).trans card.symm)),Fintype.card_fin] at p
  simp only [tag_card,← sum_filter,sum_const,nsmul_eq_mul] at p
  rw [Fintype.card_subtype,fac]
  exact_mod_cast p

#print axioms word_count
#print axioms word_prod
end PriorCheck.Wick