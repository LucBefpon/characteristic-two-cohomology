import PhaseTwo.OrbitGroundFaceSplit
import PhaseTwo.OrbitGroundFaceBase
import PhaseTwo.OrbitGroundFaceTransport
import PhaseTwo.CartanCohomology

/-! # The support of the scalar-extended graded restriction, with independent geometric witnesses -/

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


abbrev kept (P : Finset F.P) : Set d.Λ := {i | i.val ∈ face d P}

theorem in_chart (i : d.Λ) (z : E ⊗[K] (BarH red).Gr) :
    project p.bar i ((BarH_base red E).extends_theta.equiv z) = 0 ↔
      ((barChart red p).system red hs).pr i z = 0 :=
  (project_zero p.bar i _).trans (project_zero (barChart red p).iso i z).symm

theorem unit_chart (i : d.Λ) (hi : i ∉ kept d P) :
    ((barChart red p).system red hs).pr i 1 = 0 :=
  project_unit (barChart red p).iso i
    (fun he => hi (he ▸ (show (0 : d.Λ) ∈ kept d P from (face d P).zero_mem)))

include h in
theorem support :
    Supports (S := (coneHeight f.cone).Gr) ((barChart red p).system red hs) (barArrow f.cone) (kept d P)
      (coneDegree f.cone) d.charDegree :=
  supports_of_tensor (s := (barChart red p).system red hs) (f := barArrow f.cone)
    (S := (coneHeight f.cone).Gr) (P := kept d P) (d := d.charDegree)
    (V := coneDegree f.cone) (W := coneDegree t.cone)
    (B := (BarH (red.extendField E)).Gr) (C := (coneHeight t.cone).Gr)
    (δ := fun i : d.Λ => d.degree i.val)
    (cone_base f.cone t.cone).extends_theta
    (BarH_base red E).extends_theta.equiv (barArrow t.cone) (barArrow_tensor f.cone t.cone)
    (fun i a => project p.bar i a = 0) (in_chart d hs p)
    (coneDegree_base f.cone t.cone)
    (d.charDegree_iff ((red.extendField E).extendField D))
    (split_read t hs p.bar h) (unit_chart d hs p)
    (fun _ hi _ hj => (face d P).add_mem hi hj)

end
end PhaseTwo.OrbitGroundFace
