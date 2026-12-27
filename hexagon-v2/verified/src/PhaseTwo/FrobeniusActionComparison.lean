import PhaseTwo.FrobeniusActionRings
import CharTwo.BarGradedUntwist
import CharTwo.BarGradedNaturality
import CharTwo.CentralOrder

/-!
# Factored actions on evaluation targets and symbols

Transport along the comparison isomorphisms keeps the same ordinary
algebras and the prescribed group actions after pullback by Frobenius.
-/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

theorem along_factor {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    {Y : G.AlgebraAction S} (e : S ≃ₐ[K] R) (hy : Y.Equivariant X e.toAlgHom)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    Y.Over (U.alongEquiv e) G.relativeFrobenius (AlgHom.id K S) := by
  apply AlgebraAction.over_action.mpr
  intro u y
  apply e.injective
  change e (Y.rep.action u y) =
    e ((U.alongEquiv e).rep.action (G.relativeFrobenius.dual u) y)
  rw [U.alongEquiv_action,dual_action hx]
  exact (hy.on_rep u y).symm

variable [Algebra.FiniteType K A]

theorem factor_unique {X : G.AlgebraAction R} {U V : G.frobeniusTwist.AlgebraAction R}
    (s : G.Smooth)
    (hu : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hv : X.Over V G.relativeFrobenius (AlgHom.id K R)) : U = V := by
  apply AlgebraAction.equal_of_coaction
  apply AlgHom.ext
  intro x
  apply AlgebraAction.liftRight_inj R _ (G.relativeFrobenius_injective s)
  rw [AlgebraAction.over_id_iff.mp hu,AlgebraAction.over_id_iff.mp hv]

def graded (red : G.Reductive) : G.frobeniusTwist.AlgebraAction G.GrT :=
  (derived (G := G) red.smooth).alongEquiv red.extSymbol

def orderSum (red : G.Reductive) : G.frobeniusTwist.AlgebraAction G.OrderSum :=
  (derived (G := G) red.smooth).alongEquiv red.orderSumSymbol

def cone (red : G.Reductive) :
    G.frobeniusTwist.AlgebraAction (G.coneAction red.smooth).firstInvariants :=
  (derived (G := G) red.smooth).alongEquiv red.extEvaluation.symm

def involution (red : G.Reductive) :
    G.frobeniusTwist.AlgebraAction (G.involutionAction red.smooth).firstInvariants :=
  (tate (G := G) red.smooth).alongEquiv red.tateEvaluation.symm

theorem graded_factor (red : G.Reductive) :
    red.comparisonActions.graded.Over (graded red) G.relativeFrobenius (AlgHom.id K G.GrT) :=
  along_factor red.extSymbol (red.compatible red.maps red.comparisonActions).symbol.forward
    (derived_factor (G := G) red.smooth)

theorem orderSum_factor (red : G.Reductive) :
    red.orderAction.Over (orderSum red) G.relativeFrobenius (AlgHom.id K G.OrderSum) :=
  along_factor red.orderSumSymbol (red.orderSumSymbol_equivariant red.orderAction_induced).forward
    (derived_factor (G := G) red.smooth)

theorem cone_factor (red : G.Reductive) :
    red.comparisonActions.cone.Over (cone red) G.relativeFrobenius
      (AlgHom.id K (G.coneAction red.smooth).firstInvariants) :=
  along_factor red.extEvaluation.symm (red.compatible red.maps red.comparisonActions).cup.backward
    (derived_factor (G := G) red.smooth)

theorem involution_factor (red : G.Reductive) :
    red.comparisonActions.involution.Over (involution red) G.relativeFrobenius
      (AlgHom.id K (G.involutionAction red.smooth).firstInvariants) :=
  along_factor red.tateEvaluation.symm (red.compatible red.maps red.comparisonActions).tate.backward
    (tate_factor (G := G) red.smooth)

end PhaseTwo.FrobeniusAction
