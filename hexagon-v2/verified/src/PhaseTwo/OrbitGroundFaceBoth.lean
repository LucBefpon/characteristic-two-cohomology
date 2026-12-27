import PhaseTwo.OrbitGroundFaceTate
import PhaseTwo.OrbitGroundFaceSplitChart
import PhaseTwo.OrbitGroundFaceChartTransfer
import PhaseTwo.OrbitGroundFaceRationalChart

/-! # All split models give the same algebra of sections on the face -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 210000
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
    (p : GroundSection.Presentations red d)
    {P : Finset F.P} (h : OrbitField.Face.{0} f d P)


def groupChart : SectionChart d P (groupActions f.group).grTwist
    (groupHeight f.group).grade (groupDegree f.group) :=
  (coneChart f hs p.bar h).carry (form_bigraded f)

theorem cone_group_chart (z : (coneHeight f.cone).Gr) :
    (groupChart f hs p h).equiv (formGr f z) = (coneChart f hs p.bar h).equiv z :=
  (coneChart f hs p.bar h).carry_apply (form_bigraded f) z

theorem charts_action :
    (groupChart f hs p h).scheme.action = (coneChart f hs p.bar h).scheme.action :=
  (coneChart f hs p.bar h).scheme.unique _ (groupChart f hs p h).scheme.intertwines

theorem ext_chart_lift (z : (coneHeight f.cone).Gr) :
    ((coneChart f hs p.bar h).equiv z).val = p.ext.equiv ((extRetraction f.cone).lift z) :=
  (coneChart_lift f hs p.bar h z).trans (p.viaBar _).symm

theorem group_chart_lift (z : (groupHeight f.group).Gr) :
    ((groupChart f hs p h).equiv z).val = p.tate.equiv ((tateRetraction f).lift z) := by
  obtain ⟨y,rfl⟩ := (formGr f).surjective z
  rw [cone_group_chart,tate_lift,p.viaSplitting,ext_chart_lift]

theorem ext_chart_restrict (i : d.Λ) (hi : i.val ∈ face d P) (z : (H red).Gr) :
    coefficient d P i ((coneChart f hs p.bar h).equiv (extArrow f.cone z)) =
      read d i (p.ext.equiv z) := by
  obtain ⟨y,rfl⟩ := (barGr red).surjective z
  rw [bar_ext,p.viaBar]
  exact coneChart_restrict f hs p.bar h i hi y

theorem group_chart_restrict (i : d.Λ) (hi : i.val ∈ face d P) (z : (T red).Gr) :
    coefficient d P i ((groupChart f hs p h).equiv (tateArrow f.group z)) =
      read d i (p.tate.equiv z) := by
  obtain ⟨y,rfl⟩ := (splitGr red).surjective z
  have he := (congrArg (groupChart f hs p h).equiv (ext_tate f y)).trans
    (cone_group_chart f hs p h (extArrow f.cone y))
  exact (congrArg (coefficient d P i) he).trans ((ext_chart_restrict f hs p h i hi y).trans
    (congrArg (read d i) (p.viaSplitting y)).symm)

end
end PhaseTwo.OrbitGroundFace
