import PhaseTwo.OrbitGroundFaceGeoStrict
import PhaseTwo.OrbitFieldTwistScalar
import PhaseTwo.OrbitFieldPolynomial

/-! # The relative height filtration and Cartan restrictions of an arbitrary ground cone form -/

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


def coneHeight : Increasing K c.ring := half (height red c.representation)

theorem coneHeight_eq : coneHeight c = height (twist_red red) c.twist :=
  (twist_height red c.factor).symm

def coneDegree (q : ℕ) : Submodule K (coneHeight c).Gr :=
  symbols (coneHeight c) (c.polynomial q)

def coneActions : InducedActions (coneHeight c) c.representation c.twist :=
  heightActions red c.factor

def restrictBar : G.H →ₐ[K] c.ring := c.fromExt.comp G.barExt.toAlgHom

theorem restrictBar_equiv : G.cupAction.Equivariant c.representation (restrictBar c) :=
  equiv_comp G.bar_to_ext c.ext_equiv

theorem restrictBar_preserves : (BarH red).Preserves (coneHeight c) (restrictBar c) :=
  preserves red (restrictBar_equiv c)

def barArrow : (BarH red).Gr →ₐ[K] (coneHeight c).Gr := (restrictBar_preserves c).grMap

theorem barArrow_equivariant :
    (barActions red).gr.Equivariant (coneActions c).gr (barArrow c) :=
  (actions_equivariant red.smooth (barActions red) (coneActions c)
    (restrictBar_preserves c) (restrictBar_equiv c)).2.1

theorem barArrow_twist :
    (barActions red).grTwist.Equivariant (coneActions c).grTwist (barArrow c) :=
  (actions_equivariant red.smooth (barActions red) (coneActions c)
    (restrictBar_preserves c) (restrictBar_equiv c)).2.2.2

theorem cone_geom : Base (coneHeight c) (geoFil (red.extendField L) x) c.scalar :=
  half_height_base red c.scalar_extends c.representation_scalar

theorem restrictBar_scalar (a : G.H) :
    cupL (red.extendField L) x (G.scalarBarH L a) = c.scalar (restrictBar c a) := by
  change _ = c.scalar (c.fromExt (G.barExt a))
  rw [c.scalar_ext,G.scalarExt_bar,Orbit.fromExt_bar]

theorem barArrow_scalar (a : (BarH red).Gr) :
    cupMap (red.extendField L) x ((BarH_base red L).theta a) = (cone_geom c).theta (barArrow c a) :=
  (BarH_base red L).theta_natural (cone_geom c) (restrictBar_scalar c)
    (restrictBar_preserves c) (cup_preserves _ x) a

end
end PhaseTwo.OrbitGroundFace
