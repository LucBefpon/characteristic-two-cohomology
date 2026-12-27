import PhaseTwo.OrbitGroundFaceGeometric

/-! # Strictness of the actual geometric restriction on every relative height -/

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
variable [IsAlgClosed K] {F : G.Flag} (red : G.Reductive) (d : F.Data) (x : Null G)


include d in
theorem geo_strict (m : ℤ) :
    ((BarH red).space m).map (cupL red x).toLinearMap = (geoFil red x).space m := by
  obtain ⟨J,⟨_,hc,_⟩,_⟩ := paired_face.{0} red d x
  obtain ⟨u⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.height
  have h := (hc.projection u v).strict_W m
  have hv : d.W (G.cupUntwist red.smooth).rep m = Untwist.sub ((BarH red).space m) :=
    height_layers red d G.cupAction (G.cup_factors red.smooth) m
  have hz : d.W (firstUntwist (lieAct red x) red.smooth).rep m =
      Untwist.sub ((geoFil red x).space m) :=
    height_layers red d (onLieRing red x)
      (factors (OrbitField.geometricCone_factor red x) red.smooth) m
  rw [hv,hz] at h
  exact Submodule.ext fun t => show t ∈ _ ↔ t ∈ _ from
    Iff.trans (show t ∈ _ ↔ Untwist.of K _ t ∈
      (Untwist.sub ((BarH red).space m)).map (lieU red x).toLinearMap from Iff.rfl)
      ((SetLike.ext_iff.mp h) _)

omit [CharP K 2] [IsAlgClosed K] in
theorem graded_surj {C : Type} [CommRing C] [Algebra K C] {f : B →ₐ[K] C}
    {U : Increasing K B} {V : Increasing K C} (p : U.Preserves V f)
    (h : ∀ m, (U.space m).map f.toLinearMap = V.space m) :
    Function.Surjective p.grMap := by
  intro z
  induction z using V.induction with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | hom m y =>
    obtain ⟨a,ha,he⟩ := (show y.val ∈ (U.space m).map f.toLinearMap by rw [h]; exact y.property)
    exact ⟨U.term m ⟨a,ha⟩,(p.grMap_term m _).trans (congrArg (V.term m) (Subtype.ext he))⟩

end
end PhaseTwo.OrbitGroundFace
