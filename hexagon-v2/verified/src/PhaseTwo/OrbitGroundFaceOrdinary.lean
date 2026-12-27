import PhaseTwo.OrbitGroundFaceCanonical
import PhaseTwo.OrbitGroundFaceAction
import PhaseTwo.OrbitGroundFaceLabels
import PhaseTwo.BOrbit

/-! # The cone form has a canonical direct-sum decomposition before choosing a chart -/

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


open WeightBlock

def barOrdinary : Retraction (barActions red).gr (coneActions c).gr
    (BarH red).grade (coneHeight c).grade (Bdegree red) (coneDegree c) (barArrow c) :=
  (barRetraction c).adjust _ _ (barArrow_equivariant c)
    (endomorphisms_eq red (barActions red).grFactor _)

theorem barOrdinary_lift : (barOrdinary c).lift = (barRetraction c).lift := rfl

theorem coneCanonical :
    Canonical (coneActions c).gr (coneHeight c).grade (coneDegree c) :=
  (barOrdinary c).canonical (theoremB_orbit red).bar

theorem coneRelative : endomorphisms (coneActions c).grTwist (coneHeight c).grade =
    endomorphisms (coneActions c).gr (coneHeight c).grade :=
  endomorphisms_eq red (coneActions c).grFactor _

def coneLabels : Label (coneActions c).gr (coneHeight c).grade ↪
    Label (barActions red).gr (BarH red).grade :=
  (barOrdinary c).ambient (theoremB_orbit red).bar

theorem coneLabels_iff (a : Label (barActions red).gr (BarH red).grade) :
    a ∈ Set.range (coneLabels c) ↔ (part a).map (barArrow c).toLinearMap ≠ ⊥ :=
  (barOrdinary c).ambient_image (theoremB_orbit red).bar a

theorem coneLabels_occurs (a z w : Label (coneActions c).gr (coneHeight c).grade) :
    occurs a z w ↔ occurs (coneLabels c a) (coneLabels c z) (coneLabels c w) :=
  (barOrdinary c).part_occurs (theoremB_orbit red).bar a z w

end
end PhaseTwo.OrbitGroundFace
