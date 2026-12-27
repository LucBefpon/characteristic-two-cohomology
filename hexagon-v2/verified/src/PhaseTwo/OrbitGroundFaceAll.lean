import PhaseTwo.OrbitGroundFaceTate
import PhaseTwo.OrbitGroundFaceOnFace
import PhaseTwo.OrbitGroundFaceThrough

/-! # One surviving Galois face in all three realizations -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 130000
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


include h in
theorem ext_support :
    Supports (S := (coneHeight f.cone).Gr) ((extChart red p).system red hs) (extArrow f.cone)
      (kept d P) (coneDegree f.cone) d.charDegree := by
  refine Supports.through (support f t d hs p h)
    (R' := (H red).Gr) (S' := (coneHeight f.cone).Gr) (e := barGr red)
    (t := (extChart red p).system red hs) (f' := extArrow f.cone)
    (w := (AlgEquiv.refl : (coneHeight f.cone).Gr ≃ₐ[K] (coneHeight f.cone).Gr))
    ?_ ?_ ?_
  · exact WeightBlock.compatible (barChart red p) (extChart red p) (barGr red) (bar_chart red p) red hs
  · exact fun _ _ => Iff.rfl
  exact bar_ext f.cone

include h in
theorem tate_support :
    Supports (S := (groupHeight f.group).Gr) ((tateChart red p).system red hs) (tateArrow f.group)
      (kept d P) (groupDegree f.group) d.charDegree := by
  refine Supports.through (ext_support f t d hs p h)
    (R' := (T red).Gr) (S' := (groupHeight f.group).Gr) (e := splitGr red)
    (t := (tateChart red p).system red hs) (f' := tateArrow f.group) (w := formGr f)
    ?_ ?_ ?_
  · exact WeightBlock.compatible (extChart red p) (tateChart red p) (splitGr red) (split_chart red p) red hs
  · exact formGr_degree f
  exact ext_tate f

variable [FiniteDimensional K E] [IsGalois K E]

theorem extDescription :
    Description (extOrdinary f.cone) (extChart red p) red hs (ext_support f t d hs p h)
      (coneActions f.cone).grTwist :=
  describe (extOrdinary f.cone) (extChart red p) red hs (ext_support f t d hs p h)
    (coneActions f.cone).grFactor

theorem tateDescription :
    Description (tateOrdinary f) (tateChart red p) red hs (tate_support f t d hs p h)
      (groupActions f.group).grTwist :=
  describe (tateOrdinary f) (tateChart red p) red hs (tate_support f t d hs p h)
    (groupActions f.group).grFactor

structure Simultaneous (f : Forms red I J x) (t : Forms (red.extendField E)
    (I.map (G.scalarCone E red.smooth)) (J.map (G.scalarI E)) y)
    (d : F.Data) (hs : UpperField.Matches F σ) (p : GroundSection.Presentations (red.extendField E) d)
    (h : OrbitField.Face.{0} t d P) : Prop where
  ambient : WeightBlock.Simultaneous red hs p
  bar : Description (barOrdinary f.cone) (barChart red p) red hs (support f t d hs p h)
    (coneActions f.cone).grTwist
  ext : Description (extOrdinary f.cone) (extChart red p) red hs (ext_support f t d hs p h)
    (coneActions f.cone).grTwist
  tate : Description (tateOrdinary f) (tateChart red p) red hs (tate_support f t d hs p h)
    (groupActions f.group).grTwist
  projections : ∀ x, tateArrow f.group (splitGr red (barGr red x)) =
    formGr f (barArrow f.cone x)
  sections : ∀ x, (tateRetraction f).lift (formGr f x) =
    splitGr red (barGr red ((barRetraction f.cone).lift x))

theorem all : Simultaneous f t d hs p h :=
  ⟨WeightBlock.simultaneous red p hs,barDescription f t d hs p h,extDescription f t d hs p h,
    tateDescription f t d hs p h,fun z => (ext_tate f _).trans (congrArg (formGr f) (bar_ext f.cone z)),
    tate_lift f⟩

end
end PhaseTwo.OrbitGroundFace
