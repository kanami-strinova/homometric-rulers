import ShapeCodes
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {b k : ℕ}

/-- Four indices for h,a,l,j and four diagrams for λ,μ,ξ,ν.
    The unused slots of a row-filter contribution can be zero. -/
structure Label (b k : ℕ) where
  degrees : Fin 4 → Fin (k+1)
  diagrams : Fin 4 → Fin b → ℕ
  mono : ∀ i, Antitone (diagrams i)
  area_le : ∀ i, area (diagrams i) ≤ k

abbrev Codes (k : ℕ) := (Fin 4 → Fin (k+1)) × (Fin 4 → ↥((range (k+1)).powerset))

def encode (p : Label b k) : Codes k :=
  (p.degrees,fun i => ⟨cuts (p.diagrams i),code_space _ (p.area_le i)⟩)

theorem inject : Function.Injective (encode (b:=b) (k:=k)) := by
  intro p q h
  have deg : p.degrees = q.degrees := congrArg Prod.fst h
  have sh : p.diagrams = q.diagrams := by
    funext i
    exact decode_shape (p.mono i) (q.mono i)
      (congrArg Subtype.val (congrFun (congrArg Prod.snd h) i))
  cases p;cases q;congr

theorem bound_codes (k : ℕ) (pos : 0 < k) : Fintype.card (Codes k) ≤ 4096^k := by
  simp only [Codes,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,card_powerset,card_range]
  have u : k+1 ≤ 2^k := Nat.lt_two_pow_self
  calc
    _ ≤ (2^k)^4 * (2^(2*k))^4 := by gcongr <;> omega
    _ = 4096^k := by
      rw [←pow_mul,←pow_mul,←pow_add,show k*4+2*k*4=12*k by ring,pow_mul]
      norm_num

theorem count {E : Type} [Fintype E] (p : E → Label b k)
    (single : Function.Injective p) (pos : 0 < k) :
    Fintype.card E ≤ 4096^k :=
  (Fintype.card_le_of_injective _ (inject.comp single)).trans (bound_codes k pos)

#print axioms count
end PriorCheck.Shape
