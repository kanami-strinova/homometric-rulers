import StatScalar
import StatLinear
open Finset MeasureTheory ProbabilityTheory LinearCode.Gauss.Normal Matrix
open scoped ENNReal NNReal Real
noncomputable section
namespace PriorCheck.Stat
variable {I : Type} [Fintype I]

def idx (p : I × Fin 2) : Bool × I := (decide (p.2 = 1),p.1)
omit [Fintype I] in
lemma idx_inj : Function.Injective (idx (I:=I)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  simp [idx] at h
  obtain ⟨eq,rfl⟩ := h
  simp
  omega

theorem paired_scalar (I : Type) [Fintype I] : pairedLaw (law I) = iid cScalar I := by
  have a := flatten_samples (gaussianReal 0 1) Bool I
  have b := group_samples (gaussianReal 0 1) (idx (I:=I)) idx_inj
  have c := measurePreserving_pi (fun _ : Fin 2 => gaussianReal 0 1)
    (fun _ => gaussianReal 0 half) (f:=fun _ => fun x => x / Real.sqrt 2)
    (fun _ => scaled_normal)
  have d := scalar_iso.comp c
  have e := measurePreserving_pi (fun _ : I => iid (gaussianReal 0 1) (Fin 2))
    (fun _ => cScalar) (f:=fun _ => Complex.measurableEquivPi.symm ∘
      (fun x : Fin 2 → ℝ => fun i => x i / Real.sqrt 2)) (fun _ => d)
  exact (e.comp (b.comp a)).map_eq

lemma phi_integrable : Integrable phi := by
  have h : Integrable Wish.scalarWeight := by
    by_contra g
    exact Real.pi_ne_zero (Wish.scalar_int.symm.trans (integral_undef g))
  exact h.const_mul _

lemma prod_phi [DecidableEq I] (x : I → ℂ) :
    (∏ i, phi (x i)) = Wish.density 1 x := by
  simp only [phi,prod_mul_distrib, prod_const,card_univ,inv_pow,
    Wish.density,det_one,inv_one,Complex.one_re,mul_one,Wish.weight,Wish.quad,one_mulVec]
  rw [←Wish.radial_eq]
  rfl

theorem paired_density (I : Type) [Fintype I] [DecidableEq I] :
    pairedLaw (law I) = volume.withDensity (fun x => ENNReal.ofReal (Wish.density 1 x)) := by
  rw [paired_scalar, pdf_iid I cScalar phi rfl phi_integrable (fun z => by
    unfold phi Wish.scalarWeight
    positivity)]
  simp_rw [prod_phi]

#print axioms paired_scalar
#print axioms paired_density
end PriorCheck.Stat