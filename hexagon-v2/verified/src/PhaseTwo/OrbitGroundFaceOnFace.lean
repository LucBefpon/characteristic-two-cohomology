import PhaseTwo.OrbitGroundFaceOrdinary
import PhaseTwo.OrbitGroundFaceDescribe

/-! # Every splitting chart detects the same intrinsic face -/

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


variable [FiniteDimensional K E] [IsGalois K E]

theorem barDescription :
    Description (barOrdinary f.cone) (barChart red p) red hs (support f t d hs p h)
      (coneActions f.cone).grTwist :=
  describe (barOrdinary f.cone) (barChart red p) red hs (support f t d hs p h)
    (coneActions f.cone).grFactor

include h in
theorem coneLabels_test (a : ((barChart red p).system red hs).Index) (i : d.Λ) (hi : i ∈ a.val) :
    (barChart red p).labels red hs a ∈ Set.range (coneLabels f.cone) ↔ i.val ∈ face d P :=
  ((barOrdinary f.cone).ambient_active (theoremB_orbit red).bar
    (support f t d hs p h).cut ((barChart red p).labels red hs)
    ((barChart red p).labels_val red hs) a).trans
      ((support f t d hs p h).cut.active_iff hi)

omit [FiniteDimensional K E] [IsGalois K E] in
include f h in
theorem coneLabels_move (τ : E ≃ₐ[K] E) (i : d.Λ) :
    (((barChart red p).system red hs).move τ i).val ∈ face d P ↔ i.val ∈ face d P :=
  (support f t d hs p h).cut.move_iff τ i

end
end PhaseTwo.OrbitGroundFace
