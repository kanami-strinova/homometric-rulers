import GaussianRank
open Finset
noncomputable section
namespace LinearCode.Gauss
open LinearCode.Law
variable {k r n : ℕ}

private lemma surj {u : Vec k r} (hu : u ≠ 0) (y : Vec k r) :
    ∃ a : Mat k r, act a u = y := by
  by_cases h : u.1 = 0
  · have z : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    obtain ⟨f,hf⟩ := ev_change (W:=Vec k r) u.2 z
    exact ⟨(0,f y),by simp [act,h,hf]⟩
  · obtain ⟨f,hf⟩ := ev_change (W:=Vec k r) u.1 h
    refine ⟨(f y,0),?_⟩
    change ev (f y) u.1 + ev (0 : Fin r → Vec k r) u.2 = y
    rw [hf];simp [ev]

lemma contains_zero (k r : ℕ) (t : ℝ) : Hull (vertices (k:=k) (r:=r) t) (fun _ => 0) := by
  have pn := numpos (Mat k r)
  refine ⟨fun _ => 1/num (Mat k r), fun _ => by positivity,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul]
    change num (Mat k r)*(1/num (Mat k r)) = 1
    field_simp
  · rintro ⟨u,y⟩
    have hu := (mem_erase.mp u.property).1
    let F := fun (z : Vec k r) => ∑ a : Mat k r, vertices t a (u,z)
    have same (z : Vec k r) : F z = F y := by
      obtain ⟨b,hb⟩ := surj hu (z+y)
      have e (a : Mat k r) : act (a+b) u.val = y ↔ act a u.val = z := by
        rw [act_add,hb,←add_assoc,add_eq_right,← doubleV z]
        constructor
        · exact fun h => add_right_cancel h
        · exact fun h => by rw [h]
      exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun a => by
        change vertices t a (u,z) = vertices t (a+b) (u,y)
        simp only [vertices,target,entry,e])
    have total0 : ∑ z, F z = 0 := by
      unfold F
      rw [sum_comm]
      refine sum_eq_zero fun a _ => ?_
      simp only [vertices,target,entry,←mul_sum,sum_sub_distrib,sum_const,card_univ,
        sum_ite_eq,mem_univ,if_true,nsmul_eq_mul,sizeVec]
      have dp : 0 < dim k r := by unfold dim; positivity
      push_cast
      rw [mul_one_div,div_self dp.ne',sub_self,mul_zero]
    simp_rw [same] at total0
    rw [sum_const,card_univ,nsmul_eq_mul] at total0
    have p := numpos (Vec k r)
    have f : F y = 0 := (mul_eq_zero.mp total0).resolve_left p.ne'
    rw [←mul_sum]
    change 0 = _ * F y
    rw [f,mul_zero]

#print axioms contains_zero
end LinearCode.Gauss
