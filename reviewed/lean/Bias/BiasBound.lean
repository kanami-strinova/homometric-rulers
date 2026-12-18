import Differences
open Finset
noncomputable section
namespace MomentGrid

lemma propagate {f g w : ℕ → ℝ} {M : ℝ} (k j : ℕ)
    (h : ∀ i, j ≤ i → i ≤ j+k → |f i - g i| ≤ M * w i) :
    |diff k f j - diff k g j| ≤ M * mass k w j := by
  induction k generalizing j with
  | zero => exact h j le_rfl (by omega)
  | succ k ih =>
    have a := ih (j+1) (fun i hi hj => h i (by omega) (by omega))
    have b := ih j (fun i hi hj => h i hi (by omega))
    rw [diff,diff,mass,mul_add,abs_le]
    rw [abs_le] at a b
    constructor <;> linarith

lemma unit_mass (k j : ℕ) : mass k (fun _ => 1) j = 2^k := by
  induction k generalizing j with
  | zero => simp [mass]
  | succ k ih => rw [mass,ih,ih,pow_succ,mul_two]

def Mixture (k : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (a b : ℕ → ℝ), (∀ i < N, 0 ≤ a i) ∧
    (∀ i < N, 1 ≤ b i) ∧ ∀ j ≤ k, |s j - ∑ i ∈ range N, a i*(b i)^j| ≤ ε

def Series (k : ℕ) (t a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N > k, ∀ j ≤ k, |t j - ∑ i ∈ range N, a i * mon i j| ≤ ε

lemma closed_le {k : ℕ} {s : ℕ → ℝ} {U : ℝ}
    (a : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, (∀ j ≤ k, |s j - g j| ≤ ε) ∧ diff k g 0 ≤ U) :
    diff k s 0 ≤ U := by
  by_contra! bad
  let ε := (diff k s 0-U)/(2*2^k)
  have hp : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨g,hg,dg⟩ := a ε hp
  have h := propagate (f:=s) (g:=g) (w:=fun _ => 1) (M:=ε) k 0
    (fun i _ hi => by simpa using hg i (by omega))
  rw [unit_mass,abs_le] at h
  have e : ε*(2*2^k) = diff k s 0-U := div_mul_cancel₀ _ (by positivity)
  linarith

lemma positive {k : ℕ} {s : ℕ → ℝ} (a : Mixture k s) : 0 ≤ diff k s 0 := by
  by_contra! bad
  let ε := (-diff k s 0)/(2*2^k)
  have hp : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨N,A,B,ap,bp,sub⟩ := a ε hp
  have h := propagate (f:=s) (g:=fun j => ∑ i ∈ range N, A i*(B i)^j)
    (w:=fun _ => 1) (M:=ε) k 0 (fun i _ hi => by simpa using sub i (by omega))
  rw [unit_mass,abs_le] at h
  have e : ε*(2*2^k) = -diff k s 0 := div_mul_cancel₀ _ (by positivity)
  linarith [source A B N k ap bp]


lemma mass_pos {w : ℕ → ℝ} (k j : ℕ) (p : ∀ i ≤ j+k, 0 < w i) : 0 < mass k w j := by
  induction k generalizing j with
  | zero => exact p j le_rfl
  | succ k ih =>
    rw [mass]
    exact add_pos (ih (j+1) (fun i hi => p i (by omega))) (ih j (fun i hi => p i (by omega)))

theorem bias {k : ℕ} {M : ℝ} (w s t a : ℕ → ℝ) (p : ∀ j ≤ k, 0 < w j)
    (neg : a k < 0) (tail : ∀ i ≥ k, a i ≤ 0)
    (mu : Mixture k (fun j => w j*s j)) (tar : Series k (fun j => w j*t j) a)
    (err : ∀ j ≤ k, |s j - t j| ≤ M) :
    0 < (-a k*k.factorial)/mass k w 0 ∧ (-a k*k.factorial)/mass k w 0 ≤ M := by
  have ht : diff k (fun j => w j*t j) 0 ≤ a k*k.factorial := by
    apply closed_le
    intro ε ep
    obtain ⟨N,hN,he⟩ := tar ε ep
    exact ⟨_,he,target a hN tail⟩
  have hs := positive mu
  have hm := mass_pos (w:=w) k 0 (by simpa using p)
  have h := propagate (f:=fun i => w i*s i) (g:=fun i => w i*t i) (w:=w) (M:=M) k 0
    (fun i _ hi => by
      rw [←mul_sub,abs_mul,abs_of_pos (p i (by omega)),mul_comm M]
      exact mul_le_mul_of_nonneg_left (err i (by omega)) (p i (by omega)).le)
  rw [abs_le] at h
  have kpos : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  exact ⟨div_pos (mul_pos (neg_pos.mpr neg) kpos) hm,(div_le_iff₀ hm).mpr (by linarith)⟩

#print axioms positive
#print axioms closed_le
#print axioms bias
end MomentGrid

