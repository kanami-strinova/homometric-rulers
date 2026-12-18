import AllDirections
open Finset Classical
noncomputable section
namespace SRGAudit.Plant
open Bridge
variable {n : ℕ}

/-- The orbit-coordinate transform on actual canonical graph types is injective.
    This proof uses ordered injections, not a postulated orbit-size identity. -/
theorem coord_zero (v : ↥(graphs n) → ℤ)
    (h : ∀ A : Pattern n, Simple A → coord v A = 0) : ∀ F, v F = 0 := by
  let x := fun c : Fin n × Fin n → Bool => ∑ G : ↥(graphs n), v G * labelled G.val c
  have tr (b : Fin n × Fin n → Bool) :
      Walsh.tr x b = ∑ G : ↥(graphs n), v G * Walsh.tr (labelled G.val) b := by
    simp only [Walsh.tr,x,sum_mul,mul_assoc,mul_sum]
    rw [sum_comm]
  have sign (G : ↥(graphs n)) := ((graph_mem G.val).mp G.property).1
  have fixed (G : ↥(graphs n)) := ((graph_mem G.val).mp G.property).2
  have zero : x = fun _ => 0 := by
    apply Walsh.injective
    funext b
    rw [tr]
    calc
      _ = (aut (graphOf b):ℤ) * coord v (graphOf b) := by
        unfold coord
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro G _
        rw [labelled_transform (sign G),full_order_histogram,fixed G]
        ring
      _ = _ := by rw [h _ (graph_props b)];simp [Walsh.tr]
  intro F
  have eq : ∑ c : Fin n × Fin n → Bool, x c * (if canonical c = F.val then 1 else 0) = 0 := by
    simp [zero]
  unfold x at eq
  simp only [sum_mul,mul_assoc] at eq
  rw [sum_comm] at eq
  have key (G : ↥(graphs n)) :
      (∑ c : Fin n × Fin n → Bool, v G * (labelled G.val c *
          (if canonical c = F.val then 1 else 0))) =
        if G = F then v G * (embeddings (Fin n) (Fin n)).card else 0 := by
    rw [← mul_sum,canonical_counts (sign G),full_order_count,fixed G]
    by_cases ne : G = F
    · simp [ne]
    · simp [ne,show G.val ≠ F.val from fun t => ne (Subtype.ext t)]
  simp only [key,Fintype.sum_ite_eq'] at eq
  have pos : 0 < (embeddings (Fin n) (Fin n)).card :=
    card_pos.mpr ⟨id,mem_emb.mpr Function.injective_id⟩
  exact (mul_eq_zero.mp eq).resolve_right (Nat.cast_ne_zero.mpr pos.ne')

theorem coord_unique (v w : ↥(graphs n) → ℤ)
    (h : ∀ A : Pattern n, Simple A → coord v A = coord w A) : v = w := by
  have same (A : Pattern n) (ha : Simple A) :
      coord (fun F => v F - w F) A = 0 := by
    have e := h _ ha
    simpa only [coord,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr e
  exact funext fun F => sub_eq_zero.mp (coord_zero _ same F)

#print axioms coord_zero
#print axioms coord_unique
end SRGAudit.Plant
