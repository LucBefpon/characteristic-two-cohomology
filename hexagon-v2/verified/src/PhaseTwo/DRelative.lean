import PhaseTwo.Splitting
import PhaseTwo.RepIntegration
import CharTwo.BarFrobeniusGroup

/-!
# The two morphisms after postcomposition with relative Frobenius

Use the scalar extension along Frobenius of the field in the domain
of each comorphism. Both identities hold on the entire twisted ring.
-/
namespace PhaseTwo.Criteria
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.AffineGroup.AlgebraAction

variable {B : Type} [CommRing B] [Algebra K B]

omit [Algebra.FiniteType K A] in
theorem frobenius_image (Y : G.AlgebraAction B) (z : Relative.Twist K B) :
    Relative.pull K B z ∈ Y.firstInvariants := by
  apply Y.squares_le
  rw [← Relative.pull_range]
  exact ⟨z,rfl⟩

def frobenius_invariants (Y : G.AlgebraAction B) :
    Relative.Twist K B →ₐ[K] Y.firstInvariants :=
  (Relative.pull K B).codRestrict Y.firstInvariants (frobenius_image Y)

variable [IsAlgClosed K]

def after_exp (red : G.Reductive) : Relative.Twist K G.Involutions →ₐ[K] G.Cone :=
  (G.coneAction red.smooth).firstInvariants.val.comp
    ((red.extEvaluation.toAlgHom.comp (splitting red).symm.toAlgHom).comp
      (red.tateEvaluation.symm.toAlgHom.comp (frobenius_invariants (G.involutionAction red.smooth))))

def after_psi (red : G.Reductive) : Relative.Twist K G.Cone →ₐ[K] G.Involutions :=
  (G.involutionAction red.smooth).firstInvariants.val.comp
    ((red.tateEvaluation.toAlgHom.comp (splitting red).toAlgHom).comp
      (red.extEvaluation.symm.toAlgHom.comp (frobenius_invariants (G.coneAction red.smooth))))

theorem frobenius_exp (red : G.Reductive) (x : Null G) :
    (coneEval x.val x.property).comp (after_exp red) =
      (involutionEval (expPoint red x).val (expPoint red x).property).comp
        (Relative.pull K G.Involutions) := by
  apply AlgHom.ext
  intro z
  let v := frobenius_invariants (G.involutionAction red.smooth) z
  let t := red.tateEvaluation.symm v
  change coneEval x.val x.property (red.extEvaluation ((splitting red).symm t)).val =
    involutionEval (expPoint red x).val (expPoint red x).property v.val
  rw [splitting_closed,← expPoint_eval]
  simp only [t,AlgEquiv.apply_symm_apply]

theorem frobenius_psi (red : G.Reductive) (y : {g : G.Point K // g^2 = 1}) :
    (involutionEval y.val y.property).comp (after_psi red) =
      (coneEval (psiPoint red y).val (psiPoint red y).property).comp (Relative.pull K G.Cone) := by
  apply AlgHom.ext
  intro z
  let v := frobenius_invariants (G.coneAction red.smooth) z
  let a := red.extEvaluation.symm v
  change involutionEval y.val y.property (red.tateEvaluation (splitting red a)).val =
    coneEval (psiPoint red y).val (psiPoint red y).property v.val
  rw [splitting_closed,← psiPoint_eval]
  simp only [a,AlgEquiv.apply_symm_apply]

end
end PhaseTwo.Criteria
