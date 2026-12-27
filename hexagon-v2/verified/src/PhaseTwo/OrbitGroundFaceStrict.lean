import PhaseTwo.OrbitGroundFaceHeight

/-! # Strictness and surjectivity over the ground field -/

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


theorem restrictBar_strict (m : ℤ) :
    ((BarH red).space m).map (restrictBar c).toLinearMap = (coneHeight c).space m := by
  obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  apply extend_injective c.scalar_extends
  rw [HeightKernel.extend_image (G.scalarBarH_extends L) c.scalar_extends
      (p := restrictBar c) (q := cupL (red.extendField L) x) (restrictBar_scalar c),
    (BarH_base red L).layers,(cone_geom c).layers,geo_strict _ d x]

theorem barArrow_onto : Function.Surjective (barArrow c) :=
  graded_surj (restrictBar_preserves c) (restrictBar_strict c)

theorem barArrow_grade (m : ℤ) :
    ((BarH red).grade m).map (barArrow c).toLinearMap = (coneHeight c).grade m := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact (restrictBar_preserves c).grMap_grade ha
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,ha,hb⟩ := (show b.val ∈ ((BarH red).space m).map (restrictBar c).toLinearMap by
    rw [restrictBar_strict]
    exact b.property)
  exact ⟨(BarH red).term m ⟨a,ha⟩,⟨_,rfl⟩,
    ((restrictBar_preserves c).grMap_term m _).trans
      (congrArg ((coneHeight c).term m) (Subtype.ext hb))⟩

end
end PhaseTwo.OrbitGroundFace
