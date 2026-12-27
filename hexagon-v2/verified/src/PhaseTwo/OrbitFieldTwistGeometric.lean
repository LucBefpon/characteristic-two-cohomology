import PhaseTwo.OrbitFieldTwist
import PhaseTwo.COrderRestriction

/-! # Twist actions on the geometric orbit-closure rings -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit FrobeniusAction

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] (red : G.Reductive)
    (x : Null G)


def geometricCone : G.frobeniusTwist.AlgebraAction (lieRing red x) :=
  (quotient_twist red.smooth (fromExt_surj red x) (fromExt_rational red x)
    (derived_factor red.smooth)).exists.choose

def geometricGroup : G.frobeniusTwist.AlgebraAction (groupRing red x) :=
  (quotient_twist red.smooth (fromTate_surj red x) (fromTate_rational red x)
    (tate_factor red.smooth)).exists.choose

theorem geometricCone_factor :
    (onLieRing red x).Over (geometricCone red x) G.relativeFrobenius (AlgHom.id K _) :=
  (quotient_twist red.smooth (fromExt_surj red x) (fromExt_rational red x)
    (derived_factor red.smooth)).exists.choose_spec

theorem geometricGroup_factor :
    (onGroupRing red x).Over (geometricGroup red x) G.relativeFrobenius (AlgHom.id K _) :=
  (quotient_twist red.smooth (fromTate_surj red x) (fromTate_rational red x)
    (tate_factor red.smooth)).exists.choose_spec

theorem geometricCone_ext :
    (derived red.smooth).Equivariant (geometricCone red x) (fromExt red x) :=
  (FrobeniusAction.equivariant_iff red.smooth (derived_factor red.smooth)
    (geometricCone_factor red x) _).mpr (fromExt_rational red x)

theorem geometricGroup_tate :
    (tate red.smooth).Equivariant (geometricGroup red x) (fromTate red x) :=
  (FrobeniusAction.equivariant_iff red.smooth (tate_factor red.smooth)
    (geometricGroup_factor red x) _).mpr (fromTate_rational red x)

end
end PhaseTwo.OrbitField
