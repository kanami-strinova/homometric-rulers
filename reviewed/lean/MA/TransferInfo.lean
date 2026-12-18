import Invert
import GaussianScore
import Fisher
import FullRange
open Finset Joint.Runs DirectPair Filters
noncomputable section
namespace Lower

/-- The actual two matrix inverses, evaluated on the full lag parameter space. -/
def Information (S : Finset ℤ) (d : ℕ) (δ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ (K : ℤ → ℤ → ℝ) (Z : ℕ → ℕ → ℝ), Gaussian.Inv S δ K ∧
    (∀ i < d, ∀ j < d, (∑ l ∈ range d, Gaussian.trace S K i l * Z l j) =
      if i=j then 1 else 0) ∧ (∀ i < d, u i = Z i i)

variable {S : Finset ℤ} {d : ℕ} {δ : ℝ} {u : ℕ → ℝ}

theorem information (hn : 0 ≤ δ) (hu : δ ≤ 1) (span : Span S ((d:ℤ)-1))
    (ok : Complete S d) (au : Attained S d δ u) : Information S d δ u := by
  obtain ⟨K,hK⟩ := covariance_inverse S hn hu
  have inv : Gaussian.Inv S δ K := hK
  let P := Gaussian.score S K
  have hs : ∀ x ∈ S, 0 ≤ x ∧ x < d := by
    intro x hx
    have := span.2.2 x hx
    omega
  have sc : Fisher.Scores S δ d P := fun j _ => Gaussian.score_eq inv j
  obtain ⟨Z,z⟩ := inverse (range d) (Fisher.info S P) (Fisher.injective_info hn hu hs ok sc)
  have fi : Fisher.Inverse S P d Z := fun i hi j hj =>
    z i (mem_range.mpr hi) j (mem_range.mpr hj)
  refine ⟨K,Z,inv,?_,fun i hi => Fisher.diagonal_eq hn hu hs sc fi hi (au i hi)⟩
  intro i hi j hj
  simpa only [Fisher.info,P,Gaussian.trace_eq inv] using fi i hi j hj

lemma alt_sq (a : ℤ) : alt a * alt a = 1 := by unfold alt; split <;> norm_num

def flipK (K : ℤ → ℤ → ℝ) (i j : ℤ) := alt i * alt j * K i j

theorem trace_sign (S : Finset ℤ) (K : ℤ → ℤ → ℝ) (i j : ℕ) :
    Gaussian.trace S (flipK K) i j = alt i * alt j * Gaussian.trace S K i j := by
  unfold Gaussian.trace
  rw [← mul_div_assoc]
  congr 1
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have f (c e : ℤ) (k : ℕ) (h : |e-c|=(k:ℤ)) : alt k = alt c*alt e := by
    rcases abs_eq (by positivity : (0:ℤ) ≤ k) |>.mp h with h|h
    · rw [← h,alt_mul]
    · rw [show (k:ℤ) = c-e by omega,alt_mul,mul_comm]
  unfold Gaussian.M flipK
  split_ifs with a1 a2
  · rw [f _ _ _ a1, f _ _ _ a2]; ring
  all_goals ring

theorem information_sign (a : Information S d δ u) : Information S d (2-δ) u := by
  obtain ⟨K,Z,ik,iz,z⟩ := a
  refine ⟨flipK K,fun i j => alt i*alt j*Z i j,?_,?_,?_⟩
  · intro i hi j hj
    have e := ik i hi j hj
    trans alt i*alt j*(∑ l ∈ S, maCov δ i l * K l j)
    · rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [switch_cov,flipK]
      linarith only [congrArg (fun r : ℝ => (alt i*alt j*maCov δ i l*K l j)*r) (alt_sq l)]
    · rw [e];split
      next h => subst i; rw [alt_sq,mul_one]
      next => ring
  · intro i hi j hj
    trans alt i*alt j*(∑ l ∈ range d, Gaussian.trace S K i l * Z l j)
    · rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      dsimp only
      rw [trace_sign]
      linarith only [congrArg (fun r : ℝ => (alt i*alt j*Gaussian.trace S K i l*Z l j)*r) (alt_sq l)]
    · rw [iz i hi j hj];split
      next h => subst i; rw [alt_sq,mul_one]
      next => ring
  · intro i hi
    dsimp only
    rw [alt_sq,one_mul,z i hi]

def FisherPair (d : ℕ) (Q δ : ℝ) (A B : Finset ℤ) (u v : ℕ → ℝ) : Prop :=
  Valid A B d Q ∧ Information A d δ u ∧ Information B d δ v ∧
  Information A d (2-δ) u ∧ Information B d (2-δ) v ∧ 0 < total d v

theorem fisher_transfer {Q X L : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1)
    (w : Witness d Q δ X L) : ∃ A B u v, FisherPair d Q δ A B u v ∧
    X^3 ≤ L * (total d u / total d v) := by
  obtain ⟨A,B,f,g,valid,af,ag,_,_,pg,h⟩ := w
  have a := information hn hu valid.endA valid.completeA af
  have b := information hn hu valid.endB valid.completeB ag
  exact ⟨A,B,f,g,⟨valid,a,b,information_sign a,information_sign b,pg⟩,h⟩

#print axioms information
#print axioms trace_sign
#print axioms information_sign
#print axioms fisher_transfer
end Lower

