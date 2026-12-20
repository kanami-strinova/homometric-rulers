import WickWords
open Finset Classical
noncomputable section
namespace PriorCheck.Wick
open LinearCode.Gauss
variable {I : Type} [Fintype I] {j : ℕ}

def tensor (S : Finset (Idx I)) (c : Idx I → ℝ) (j : ℕ) (w : Word I j) :=
  if hist w ∈ S then c (hist w) * fac (hist w) / j.factorial else 0

theorem tensor_symm (S : Finset (Idx I)) (c : Idx I → ℝ) (w : Word I j)
    (u : Equiv.Perm (Fin j)) : tensor S c j (w ∘ u) = tensor S c j w := by
  have e : hist (w ∘ u) = hist w := by
    funext i
    exact Fintype.card_congr (u.subtypeEquiv (fun _ => Iff.rfl))
  simp only [tensor,e]

lemma tensor_slice (S : Finset (Idx I)) (c v : Idx I → ℝ) (j : ℕ) :
    (∑ w : Word I j, tensor S c j w * v (hist w)) =
      ∑ a ∈ S.filter (fun a => degree a=j), c a * v a := by
  let T := S.filter (fun a => degree a=j)
  have maps : ∀ w ∈ univ.filter (fun w : Word I j => hist w ∈ S), hist w ∈ T := by
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2,hist_degree w⟩
  simp only [tensor,ite_mul,zero_mul,← sum_filter]
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun a ha => ?_
  have info := mem_filter.mp ha
  have equ : {w ∈ univ.filter (fun w : Word I j => hist w ∈ S) | hist w = a} =
      univ.filter (fun w : Word I j => hist w = a) := by
    ext w
    by_cases eq : hist w = a <;> simp [eq,info.1]
  rw [equ]
  apply Eq.trans (sum_congr rfl (g:=fun _ : Word I j => c a * fac a / j.factorial * v a)
    (fun w hw => by rw [(mem_filter.mp hw).2]))
  have h := word_count a info.2
  rw [Fintype.card_subtype] at h
  rw [sum_const,nsmul_eq_mul]
  have p : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp
  rw [← h]
  ring

lemma tensor_contract (S : Finset (Idx I)) (c : Idx I → ℝ) (h : I → ℝ) :
    (∑ j ∈ S.image degree, ∑ w, tensor S c j w * ∏ k, h (w k)) =
      ∑ a ∈ S, c a * mon a h := by
  have u (j : ℕ) := tensor_slice S c (fun a => mon a h) j
  simp only [word_prod,u]
  exact sum_fiberwise_of_maps_to (g:=degree) (fun i hi => mem_image_of_mem _ hi) _

lemma tensor_energy (S : Finset (Idx I)) (c : Idx I → ℝ) (s : ℝ) :
    (∑ j ∈ S.image degree, (j.factorial:ℝ) * s^(2*j) * ∑ w, (tensor S c j w)^2) =
      ∑ a ∈ S, fac a * s^(2*degree a) * (c a)^2 := by
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=S.image degree) (g:=degree)
    (fun i hi => mem_image_of_mem _ hi) (fun a => fac a * s^(2*degree a) * (c a)^2)]
  refine sum_congr rfl fun j _ => ?_
  let v := fun a => fac a * s^(2*degree a) * c a
  apply Eq.trans _ (Eq.trans (tensor_slice S c v j) _)
  · rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [tensor,v,hist_degree]
    split
    · have p : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      field_simp
      ring
    · ring
  · exact sum_congr rfl fun _ _ => by unfold v;ring

lemma pos_deg (a : Idx I) (ha : a ≠ 0) : 0 < degree a := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! no; exact ha (funext no)
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma mon_zero (a : Idx I) (ha : a ≠ 0) : mon a 0 = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! no; exact ha (funext no)
  exact prod_eq_zero (mem_univ i) (zero_pow hi)

#print axioms tensor_contract
#print axioms tensor_energy
end PriorCheck.Wick