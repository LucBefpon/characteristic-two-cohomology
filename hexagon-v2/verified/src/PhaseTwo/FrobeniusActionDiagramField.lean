import PhaseTwo.FrobeniusActionDiagram
import PhaseTwo.FrobeniusActionStable

/-! # Scalar extension for all arrows of the factored comparison -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable [Algebra.FiniteType K A]

theorem cone_change (red : G.Reductive) (x : (G.coneAction red.smooth).firstInvariants) :
    (cone (red.extendField L)).ρ (red.scalarConeFirst L x) =
      change (G := G) red.smooth (red.coneFirst_extends L) ((cone red).ρ x) :=
  (change_iff (G := G) red.smooth (red.coneFirst_extends L)
    (cone_factor red) (cone_factor (red.extendField L))).mpr
      (BarFunctor.scalarActions L red).cone x

theorem involution_change (red : G.Reductive)
    (x : (G.involutionAction red.smooth).firstInvariants) :
    (involution (red.extendField L)).ρ (red.scalarIFirst L x) =
      change (G := G) red.smooth (red.involutionFirst_extends L) ((involution red).ρ x) :=
  (change_iff (G := G) red.smooth (red.involutionFirst_extends L)
    (involution_factor red) (involution_factor (red.extendField L))).mpr
      (BarFunctor.scalarActions L red).involution x

theorem graded_change (red : G.Reductive) (x : G.GrT) :
    (graded (red.extendField L)).ρ (G.scalarGrT L x) =
      change (G := G) red.smooth (G.scalarGrT_extends L) ((graded red).ρ x) :=
  (change_iff (G := G) red.smooth (G.scalarGrT_extends L)
    (graded_factor red) (graded_factor (red.extendField L))).mpr
      (BarFunctor.scalarActions L red).graded x

theorem orderSum_change (red : G.Reductive) (x : G.OrderSum) :
    (orderSum (red.extendField L)).ρ (G.scalarOrderSum L x) =
      change (G := G) red.smooth (G.scalarOrderSum_extends L) ((orderSum red).ρ x) :=
  (change_iff (G := G) red.smooth (G.scalarOrderSum_extends L)
    (orderSum_factor red) (orderSum_factor (red.extendField L))).mpr
      (red.orderSum_coaction L red.orderAction_induced (red.extendField L).orderAction_induced) x

end PhaseTwo.FrobeniusAction
