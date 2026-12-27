import PhaseTwo.OrbitGroundFacePresentation
import PhaseTwo.OrbitGroundFaceCanonical

/-! # The split presentation of the Lie-side invariant forms over the ground field -/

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
open GroundSection WeightBlock
variable {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : UpperField.Matches F σ)
    (p : GroundSection.Isomorphism d (barActions red).grTwist (BarH red).grade (Bdegree red))
    {P : Finset F.P} (h : OrbitField.Face.{0} f d P)


def coneChart : SectionChart d P (coneActions f.cone).grTwist
    (coneHeight f.cone).grade (coneDegree f.cone) :=
  (barRetraction f.cone).chart p red hs (fun x => (split_read f hs p h x).1)

theorem coneChart_lift (y : (coneHeight f.cone).Gr) :
    ((coneChart f hs p h).equiv y).val = p.equiv ((barRetraction f.cone).lift y) :=
  (barRetraction f.cone).chart_apply p red hs (fun x => (split_read f hs p h x).1) y

theorem coneChart_restrict (i : d.Λ) (hi : i.val ∈ face d P) (x : (BarH red).Gr) :
    coefficient d P i ((coneChart f hs p h).equiv (barArrow f.cone x)) =
      read d i (p.equiv x) :=
  (barRetraction f.cone).chart_preserved p red hs (fun x => (split_read f hs p h x).1) i hi x

end
end PhaseTwo.OrbitGroundFace
