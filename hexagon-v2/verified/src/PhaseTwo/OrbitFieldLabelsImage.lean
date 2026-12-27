import PhaseTwo.OrbitFieldLabelsSubfield
import PhaseTwo.OrbitFieldLabelsMinimal

/-! Every label coming from a finite Galois extension descends over its separable stabilizer field. -/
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
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable (E : Type) [Field E] [Algebra K E] [CharP E 2] [Algebra E L] [IsScalarTower K E L]
variable [IsAlgClosed L] [FiniteDimensional K E] [IsGalois K E]

omit [FiniteDimensional K E] in
theorem cone_image_field (I : coneClosures (red.extendField E)) :
    ((coneLabels red E).field I).map (IsScalarTower.toAlgHom K E L) =
      (coneLabels red L).separable (coneExtend red L E I) :=
  LabelAction.image_field _ _ _ (coneExtend_move red L E) I

omit [IsAlgClosed L] [FiniteDimensional K E] [IsGalois K E] in
theorem cone_relative_ascent (M : IntermediateField K E) (I : coneClosures (red.extendField E))
    (F : IntermediateField K L) (h : M.map (IsScalarTower.toAlgHom K E L) ≤ F)
    (hM : ∃ i, coneExtend red E M i = I) :
    ∃ J, coneExtend red L F J = coneExtend red L E I := by
  obtain ⟨i,hi⟩ := hM
  let := Algebra.compHom L (algebraMap M E)
  let := IsScalarTower.of_compHom M E L
  have hm : ∀ x : K, algebraMap K L x = algebraMap M L (algebraMap K M x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply K E L,IsScalarTower.algebraMap_apply M E L,
      ← IsScalarTower.algebraMap_apply K M E]
  let := IsScalarTower.of_algebraMap_eq hm
  obtain ⟨J,hJ⟩ := cone_ascend red L M F i (fun b => h
    ((IntermediateField.mem_map _).mpr ⟨b.val,b.property,rfl⟩))
  exact ⟨J,hJ.trans ((coneExtend_comp red E M L i).symm.trans (congrArg (coneExtend red L E) hi))⟩

theorem cone_image_ascent (I : coneClosures (red.extendField E))
    (F : IntermediateField K L) (h : (coneLabels red L).separable (coneExtend red L E I) ≤ F) :
    ∃ J, coneExtend red L F J = coneExtend red L E I := by
  rw [← cone_image_field] at h
  exact cone_relative_ascent red L E ((coneLabels red E).field I) I F h
    (cone_field_of_definition red E I).exists

omit [FiniteDimensional K E] in
theorem group_image_field (I : involutionClosures (red.extendField E)) :
    ((groupLabels red E).field I).map (IsScalarTower.toAlgHom K E L) =
      (groupLabels red L).separable (groupExtend red L E I) :=
  LabelAction.image_field _ _ _ (groupExtend_move red L E) I

omit [IsAlgClosed L] [FiniteDimensional K E] [IsGalois K E] in
theorem group_relative_ascent (M : IntermediateField K E) (I : involutionClosures (red.extendField E))
    (F : IntermediateField K L) (h : M.map (IsScalarTower.toAlgHom K E L) ≤ F)
    (hM : ∃ i, groupExtend red E M i = I) :
    ∃ J, groupExtend red L F J = groupExtend red L E I := by
  obtain ⟨i,hi⟩ := hM
  let := Algebra.compHom L (algebraMap M E)
  let := IsScalarTower.of_compHom M E L
  have hm : ∀ x : K, algebraMap K L x = algebraMap M L (algebraMap K M x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply K E L,IsScalarTower.algebraMap_apply M E L,
      ← IsScalarTower.algebraMap_apply K M E]
  let := IsScalarTower.of_algebraMap_eq hm
  obtain ⟨J,hJ⟩ := group_ascend red L M F i (fun b => h
    ((IntermediateField.mem_map _).mpr ⟨b.val,b.property,rfl⟩))
  exact ⟨J,hJ.trans ((groupExtend_comp red E M L i).symm.trans (congrArg (groupExtend red L E) hi))⟩

theorem group_image_ascent (I : involutionClosures (red.extendField E))
    (F : IntermediateField K L) (h : (groupLabels red L).separable (groupExtend red L E I) ≤ F) :
    ∃ J, groupExtend red L F J = groupExtend red L E I := by
  rw [← group_image_field] at h
  exact group_relative_ascent red L E ((groupLabels red E).field I) I F h
    (group_field_of_definition red E I).exists

end
end PhaseTwo.OrbitFieldLabels
