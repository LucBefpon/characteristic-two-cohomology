import PhaseTwo.OrbitGroundFaceOrdinary
import PhaseTwo.OrbitGroundFaceScalar

/-! # Naturality of the multiplicative graded section over arbitrary extensions -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open OrbitField
variable {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)


theorem bar_lift (y : (coneHeight c).Gr) :
    (barRetraction u).lift ((cone_base c u).theta y) =
      (BarH_base red E).theta ((barRetraction c).lift y) :=
  (barOrdinary c).lift_base (BarH_base red E).extends_theta (cone_base c u).extends_theta
    ((BarH_base red E).theta_coaction (G.scalarBarH_coaction E)
      (barActions red).onGr (barActions (red.extendField E)).onGr)
    ((cone_base c u).theta_coaction (c.toForm_representation u)
      (coneActions c).onGr (coneActions u).onGr)
    (barOrdinary u) (BarH_base red E).grade (cone_base c u).grade (barArrow_base c u) y

theorem bar_lift_tensor (y : E ⊗[K] (coneHeight c).Gr) :
    (barRetraction u).lift ((cone_base c u).extends_theta.equiv y) =
      (BarH_base red E).extends_theta.equiv (Algebra.TensorProduct.map (AlgHom.id E E) (barRetraction c).lift y) :=
  tensor_natural (cone_base c u).extends_theta (BarH_base red E).extends_theta
    (barRetraction c).lift (barRetraction u).lift (bar_lift c u) y

end
end PhaseTwo.OrbitGroundFace
