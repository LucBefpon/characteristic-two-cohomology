import PhaseTwo.SquarePairPerfect
import PhaseTwo.SquarePairField
import PhaseTwo.ACPull

/-! # Agreement with the canonical maps of Theorem D over closed fields -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.PhaseTwo.AC
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable [IsAlgClosed K]

theorem exponential (x : Null G) :
    Paired red (coneEval x.val x.property)
      (involutionEval (expPoint red x).val (expPoint red x).property) := by
  intro a
  change coneEval x.val x.property (evalExt red a) =
    involutionEval (expPoint red x).val (expPoint red x).property (G.evalT (splitting red a))
  rw [evalExt_apply,evalT_eq_tateEvaluation red,splitting_closed]
  exact (expPoint_pullback_eq_splitting red x a).symm

theorem logarithm (g : {g : G.Point K // g ^ 2 = 1}) :
    Paired red (coneEval (psiPoint red g).val (psiPoint red g).property)
      (involutionEval g.val g.property) := by
  have h := exponential red (psiPoint red g)
  rw [expPoint_psiPoint] at h
  exact h

theorem forward_closed : forward red = frobExpRingHom red := by
  apply RingHom.ext
  intro b
  exact cone_ext fun x => ((exponential red x).forward_eq b).trans (frobExpRingHom_eval red x b).symm

theorem backward_closed : backward red = frobPsiRingHom red := by
  apply RingHom.ext
  intro a
  apply involution_ext red
  intro x
  exact ((logarithm red (expPoint red x)).backward_eq a).trans
    (frobPsiRingHom_eval red (expPoint red x) a).symm

theorem points_closed (x : Null G) :
    points red K (coneEval x.val x.property) =
      involutionEval (expPoint red x).val (expPoint red x).property :=
  (points_iff red _ _).mpr (exponential red x)

theorem points_symm_closed (g : {g : G.Point K // g ^ 2 = 1}) :
    (points red K).symm (involutionEval g.val g.property) =
      coneEval (psiPoint red g).val (psiPoint red g).property :=
  (paired_symm red _).left (logarithm red g)

end
end PhaseTwo.SquarePair
