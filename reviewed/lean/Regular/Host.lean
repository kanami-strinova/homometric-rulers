import Character
open Finset
noncomputable section
namespace SRGAudit
variable {V : Type} [Fintype V]

def adj (W : V → V → ℤ) (x y : V) : ℤ := if W x y = -1 then 1 else 0

theorem params (W : V → V → ℤ) (q : ℤ) (size : (Fintype.card V : ℤ) = q^2)
    (sq : ∀ x y, W x y * W x y = 1)
    (rs : ∀ x, ∑ t, W x t = q)
    (orth : ∀ x y, x ≠ y → ∑ t, W x t * W y t = 0) :
    (∀ x, 2 * ∑ t, adj W x t = q^2-q) ∧
    ∀ x y, x ≠ y → 4 * (∑ t, adj W x t * adj W y t) = q^2-2*q := by
  have a (x y : V) : 2 * adj W x y = 1 - W x y := by
    have h : (W x y - 1) * (W x y + 1) = 0 := by linarith [sq x y]
    rcases mul_eq_zero.mp h with h|h
    · have h' : W x y = 1 := by linarith
      simp [adj,h']
    · have h' : W x y = -1 := by linarith
      rw [adj, if_pos h',h']
      norm_num
  have u : (∑ _t : V, (1:ℤ)) = q^2 := by simp [size]
  constructor
  · intro x; simp only [mul_sum, a, sum_sub_distrib, u, rs]
  intro x y hxy
  have b (t : V) : 4 * (adj W x t * adj W y t) =
      1 - W x t - W y t + W x t * W y t := by
    calc
      _ = 2 * adj W x t * (2 * adj W y t) := by ring
      _ = _ := by rw [a, a];ring
  rw [mul_sum]
  simp only [b, sum_add_distrib, sum_sub_distrib, orth x y hxy, u, rs]
  ring

variable {X L : Type} [AddCommGroup L] [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]

theorem host_parameters (w : Pairing L) (π : X → X ≃ L)
    (hz : ∀ x, π x x = 0) (σ : X → X → ℤ) (hs : ∀ x y, σ x y * σ x y = 1)
    (hd : ∀ x, σ x x = 1) (hsy : ∀ x y, σ x y = σ y x) (x0 : X) :
    let W := fun p t : X × L => w.host π σ p.1 p.2 t.1 t.2
    let q := (Fintype.card L : ℤ)
    (∀ p, adj W p p = 0) ∧ (∀ p t, adj W p t = adj W t p) ∧
    (∀ p, 2 * ∑ t, adj W p t = q^2-q) ∧
    ∀ p r, p ≠ r → 4 * (∑ t, adj W p t * adj W r t) = q^2-2*q := by
  intro W q
  refine ⟨?_,?_,params W q ?_ ?_ ?_ ?_⟩
  · rintro ⟨x,u⟩;simp [adj,W,Pairing.host,hz,hd,w.zero]
  · rintro ⟨x,u⟩ ⟨y,v⟩
    have h : W (x,u) (y,v) = W (y,v) (x,u) := by
      change w.host π σ x u y v = w.host π σ y v x u
      unfold Pairing.host;rw [hsy x y];ring
    simp only [adj,h]
  · simp [q,Fintype.card_prod,Fintype.card_congr (π x0),pow_two]
  · rintro ⟨x,u⟩ ⟨y,v⟩
    let r := w.χ u (π x y)
    let t := w.χ v (π y x)
    change σ x y * r * t * (σ x y * r * t) = 1
    calc
      _ = σ x y * σ x y * (r*r) * (t*t) := by ring
      _ = 1 := by unfold r t;rw [hs,w.sq,w.sq];ring
  · rintro ⟨x,u⟩;rw [Fintype.sum_prod_type]; exact w.rows π hz σ hd x u
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    rw [Fintype.sum_prod_type]
    exact (w.gram π σ hs x y u v).trans (if_neg (fun e => h (Prod.ext e.1 e.2)))
end SRGAudit
