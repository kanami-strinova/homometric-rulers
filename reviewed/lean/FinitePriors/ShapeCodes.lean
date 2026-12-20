import ShapeGrowth
open Finset Classical
noncomputable section
namespace PriorCheck.Shape

variable {b k : ℕ}

def endRow (lam : Fin b → ℕ) (i : Fin b) := ∑ j, if j ≤ i then lam j else 0
def startRow (lam : Fin b → ℕ) (i : Fin b) := ∑ j, if j < i then lam j else 0
def cuts (lam : Fin b → ℕ) := (univ.filter (fun i => 0 < lam i)).image (endRow lam)

lemma step (lam : Fin b → ℕ) (i : Fin b) :
    endRow lam i = startRow lam i + lam i := by
  have e (j : Fin b) : (if j ≤ i then lam j else 0) =
      (if j < i then lam j else 0) + (if j=i then lam i else 0) := by
    split_ifs <;> subst_vars <;> omega
  simp only [endRow,startRow,e,sum_add_distrib,Fintype.sum_ite_eq']

lemma before (lam : Fin b → ℕ) {i j : Fin b} (h : i < j) :
    endRow lam i ≤ startRow lam j := by
  apply sum_le_sum
  intro t _
  split_ifs <;> omega

lemma later (lam : Fin b → ℕ) {i j : Fin b} (h : i ≤ j) :
    endRow lam i ≤ endRow lam j := by
  apply sum_le_sum
  intro t _
  split_ifs <;> omega

lemma mismatch {lam mu : Fin b → ℕ} (mono : Antitone lam)
    (i : Fin b) (eq : startRow lam i = startRow mu i) (diff : lam i < mu i) :
    cuts lam ≠ cuts mu := by
  intro same
  by_cases e : lam i = 0
  · have mem : endRow mu i ∈ cuts lam := same.symm ▸ mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    obtain ⟨j,h,z⟩ := mem_image.mp mem
    have p : 0 < lam j := (mem_filter.mp h).2
    have hj : j < i := lt_of_not_ge (fun he => by have := mono he; omega)
    have hi := before lam hj
    rw [step mu i] at z
    omega
  have mem : endRow lam i ∈ cuts mu := same ▸ mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  obtain ⟨j,_,z⟩ := mem_image.mp mem
  rw [step lam i] at z
  rcases lt_or_ge j i with cj|cj
  · have := before mu cj;omega
  · have := later mu cj;rw [step mu i] at this;omega

theorem decode_shape {lam mu : Fin b → ℕ}
    (lh : Antitone lam) (mh : Antitone mu) (h : cuts lam = cuts mu) :
    lam = mu := by
  by_contra neq
  let S := univ.filter (fun i => lam i ≠ mu i)
  have ne : S.Nonempty := by
    obtain ⟨i,v⟩ := Function.ne_iff.mp neq
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  let i := S.min' ne
  have diff : lam i ≠ mu i := (mem_filter.mp (S.min'_mem ne)).2
  have eq : startRow lam i = startRow mu i := by
    refine sum_congr rfl fun j _ => ?_
    split
    · next e =>
      by_contra bad
      exact (not_le_of_gt e) (S.min'_le j (mem_filter.mpr ⟨mem_univ _,bad⟩))
    · rfl
  rcases lt_or_gt_of_ne diff with lo|hi
  · exact mismatch lh i eq lo h
  exact mismatch mh i eq.symm hi h.symm

theorem code_space (lam : Fin b → ℕ) (bound : area lam ≤ k) :
    cuts lam ∈ (range (k+1)).powerset := by
  apply mem_powerset.mpr
  intro x h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  apply mem_range.mpr
  exact Nat.lt_succ_of_le ((show endRow lam i ≤ area lam by
    apply sum_le_sum;intro j _;split <;> omega).trans bound)

#print axioms decode_shape
#print axioms code_space
end PriorCheck.Shape
