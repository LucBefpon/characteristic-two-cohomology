import PhaseTwo.OrbitGroundFaceTower
import PhaseTwo.OrbitGroundFaceRetraction

/-! # The canonical ground-field section realizes projection to the face in every Galois chart -/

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
open WeightBlock GroundSection
variable {F : ((G.extendField E).extendField D).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) (p : GroundSection.Presentations (red.extendField E) d)
    {P : Finset F.P} (h : OrbitField.Face.{0} t d P)


abbrev BarRetraction (c : ConeForm red I x) :=
  Retraction (barActions red).grTwist (coneActions c).grTwist
    (BarH red).grade (coneHeight c).grade (Bdegree red) (coneDegree c) (barArrow c)

theorem strict_bar : Strict (barActions red).grTwist (coneActions c).grTwist
    (BarH red).grade (coneHeight c).grade (barArrow c) :=
  ⟨barArrow_onto c,barArrow_twist c,barArrow_grade c⟩

variable [FiniteDimensional K E] [IsGalois K E]
include hs p h

theorem retract_at : Nonempty (BarRetraction f.cone) := by
  let w := (WeightBlock.simultaneous red p hs).bar
  exact (support f t d hs p h).retract w.commutant w.multiplicative
    (strict_bar f.cone) w.degree

theorem bar_select (b : BarRetraction f.cone) (z : (BarH red).Gr) :
    b.lift (barArrow f.cone z) =
      ((barChart red p).system red hs).select
        (active ((barChart red p).system red hs) (kept d P)) z := by
  let w := (WeightBlock.simultaneous red p hs).bar
  exact b.select (support f t d hs p h) w.commutant w.multiplicative z

end
end PhaseTwo.OrbitGroundFace
