import PhaseTwo.OrbitFieldLabelsModels
import PhaseTwo.OrbitFieldLabelsAction

/-! Coefficient conjugation preserves both closure posets over arbitrary extensions. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField OrbitFieldStabilizer OrbitFieldMarkedPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitFieldSplit
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]

theorem cone_translate (σ : E ≃ₐ[K] E) (I : Ideal (G.extendField E).Cone)
    (hi : I ∈ coneClosures (red.extendField E)) :
    translate (coneModel red E) σ I ∈ coneClosures (red.extendField E) := by
  let L := AlgebraicClosure E
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  exact (geometric_cone L (red.extendField E)).mp (geometric_translate _ _ _
    (coneCompatible red L) (coneCompatible red E) (coneCompatible (red.extendField E) L) σ I
      ((geometric_cone L (red.extendField E)).mpr hi))

def coneLabels : LabelAction K E (coneClosures (red.extendField E)) :=
  labelAction (coneModel red E) _ (cone_translate red E)

theorem cone_move (σ : E ≃ₐ[K] E) (I : coneClosures (red.extendField E)) :
    ((coneLabels red E).move σ I).val = translate (coneModel red E) σ I.val := rfl

theorem cone_move_base (σ : E ≃ₐ[K] E) (I : coneClosures red) :
    (coneLabels red E).move σ (coneBase red E I) = coneBase red E I :=
  Subtype.ext (translate_map (coneModel red E) σ I.val)

theorem group_translate (σ : E ≃ₐ[K] E) (I : Ideal (G.extendField E).Involutions)
    (hi : I ∈ involutionClosures (red.extendField E)) :
    translate (groupModel red E) σ I ∈ involutionClosures (red.extendField E) := by
  let L := AlgebraicClosure E
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  exact (geometric_group L (red.extendField E)).mp (geometric_translate _ _ _
    (groupCompatible red L) (groupCompatible red E) (groupCompatible (red.extendField E) L) σ I
      ((geometric_group L (red.extendField E)).mpr hi))

def groupLabels : LabelAction K E (involutionClosures (red.extendField E)) :=
  labelAction (groupModel red E) _ (group_translate red E)

theorem group_move (σ : E ≃ₐ[K] E) (I : involutionClosures (red.extendField E)) :
    ((groupLabels red E).move σ I).val = translate (groupModel red E) σ I.val := rfl

theorem group_move_base (σ : E ≃ₐ[K] E) (I : involutionClosures red) :
    (groupLabels red E).move σ (groupBase red E I) = groupBase red E I :=
  Subtype.ext (translate_map (groupModel red E) σ I.val)

end
end PhaseTwo.OrbitFieldLabels
