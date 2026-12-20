import ShortPlant
open Finset Classical
noncomputable section
namespace SRGAudit.Plant.Short
open Bridge
variable {k r n m : ℕ}

abbrev Edge (m : ℕ) := X m × X m
abbrev Switch (m : ℕ) := Edge m → Bool
variable (p : Placement r k m)
def marks (b : Switch m) : Finset (Edge m) :=
  univ.filter (fun e => e.1 ∈ p.H ∧ e.1 ≠ e.2 ∧ b e = true)
def sig (b : Switch m) := signs Prod.fst Prod.snd (marks p b).toList
def host (b : Switch m) := matrix (bits (Fin m)) p.s (sig p b)
def code (P : X m → X m → ℕ) : Switch m :=
  fun e => decide (e.1 ∈ p.H ∧ e.1 ≠ e.2 ∧ P e.1 e.2 = 1)

theorem reg (b : Switch m) : regular (host p b) := by
  have h := switched_parameters (bits (Fin m)) p.s p.ready.diag Prod.fst Prod.snd
    (marks p b).toList 0
  simp only [order,Nat.cast_pow,Nat.cast_ofNat] at h
  exact ⟨good_matrix _ _ p.ready.diag _ _ _,h⟩

lemma phase_list (A : Pattern n) (f : Fin n → X m) (ms : List (Edge m)) :
    phase A (signs Prod.fst Prod.snd ms) f =
      (ms.map fun e => if parity A f e.1 e.2 = 1 then (-1:ℤ) else 1).prod := by
  induction ms with
  | nil => simp [phase,signs]
  | cons e ms ih =>
    rw [signs,flip_phase,sign_of_parity,ih,List.map_cons,List.prod_cons,mul_comm]
    rfl

theorem phase_walsh (A : Pattern n) (f : Fin n → X m) (b : Switch m) :
    phase A (sig p b) f = Walsh.char b (code p (parity A f)) := by
  rw [sig,phase_list,prod_map_toList,marks,prod_filter,Walsh.char]
  refine prod_congr rfl ?_
  intro e _
  simp only [Walsh.sign,code,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hx : e.1 ∈ p.H <;> by_cases hy : e.1 ≠ e.2 <;> cases hb : b e <;>
    simp [hx,hy,hb]

theorem phase_low (hr : r ≤ k) (hn : n ≤ r) {A : Pattern n} (sa : Simple A)
    (f : Fin n → X m) (ok : ∀ x, (∑ y, parity A f x y • label p x y) = 0)
    (b : Switch m) : phase A (sig p b) f = 1 := by
  rw [phase_walsh,Walsh.char]
  refine prod_eq_one fun e _ => ?_
  simp only [Walsh.sign,code,Bool.and_eq_true,decide_eq_true_eq]
  rw [if_neg]
  rintro ⟨_,hx,ne,he⟩
  exact no_hit p hr hn sa f ok _ hx _ ne he

theorem full_moment {A : Pattern n} (sa : Simple A) (b : Switch m) :
    (∑ f, Nec.term A (host p b) f) =
    moment (bits (Fin m)) (label p) (sig p b) A := by
  let w := bits (Fin m)
  let U := fun a c : Points m => sig p b a.1 c.1 * w.χ a.2 (p.s a.1 c.1)
  have eq : host p b = undirected U := by
    funext x y
    unfold host matrix Pairing.host undirected U w
    ring
  rw [eq]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X m) (fun _ => X m)
  let H := fun t : (Fin n → X m) × (Fin n → X m) =>
    contribution A U (fun i => (t.1 i,t.2 i))
  calc
    _ = ∑ t, H t := by
      rw [← Equiv.sum_comp e H]
      exact sum_congr rfl fun f _ => factor_one U f upper orient A sa.1 sa.2.1
    _ = _ := by rw [Fintype.sum_prod_type];rfl

#print axioms full_moment
#print axioms phase_walsh
end SRGAudit.Plant.Short
