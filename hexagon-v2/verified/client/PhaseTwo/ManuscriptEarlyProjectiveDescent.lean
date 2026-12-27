import PhaseTwo.ManuscriptEarlyDescent
import Mathlib.Algebra.Module.Projective

/-! # Descent along the split projective cover in Corollary 10.2 -/

namespace PhaseTwo.Manuscript.Descent
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Flatness of a projective algebra, tested on arbitrary module
inclusions by embedding the first tensor factor into a free module. -/
theorem flat_of_projective [Module.Projective R S] : OrbitOpen.Flat R S := by
  intro M N _ _ _ _ f hf x y he
  obtain ⟨s,hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R S)
  have hmono : Function.Injective (s.rTensor M) := by
    apply Function.LeftInverse.injective
      (g := (Finsupp.linearCombination R (id : S → S)).rTensor M)
    intro z
    rw [← LinearMap.rTensor_comp_apply,hs,LinearMap.rTensor_id_apply]
  apply hmono
  let b := Module.Free.chooseBasis R (S →₀ R)
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply,TensorProduct.equivFinsuppOfBasisLeft_apply,
    ← LinearMap.rTensor_comp_apply,← LinearMap.rTensor_comp_apply]
  apply hf
  let p := (b.coord i).comp s
  exact (OrbitOpen.coeff_natural p f x).trans
    ((congrArg (OrbitOpen.coeff p) he).trans (OrbitOpen.coeff_natural p f y).symm)

theorem gorenstein_of_split_projective [IsNoetherianRing R] [Module.Projective R S]
    (u : S →ₗ[R] R) (hu : u 1 = 1) (hs : Gorenstein S) : Gorenstein R :=
  gorenstein_of_split_flat flat_of_projective u hu hs

end
end PhaseTwo.Manuscript.Descent
