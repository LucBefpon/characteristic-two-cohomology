import PhaseTwo.OrbitFieldLabelsRelative
import PhaseTwo.OrbitFieldLabelsExtension

/-! The stabilizer field is exactly the least intermediate field of definition. -/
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
variable [FiniteDimensional K E] [IsGalois K E] (F : IntermediateField K E)

theorem cone_defined_iff (I : coneClosures (red.extendField E)) :
    (∃ J, coneExtend red E F J = I) ↔ (coneLabels red E).field I ≤ F := by
  rw [LabelAction.field_le_iff]
  have h := relative_descent (coneModel red E) F (coneModel red F) (coneModel (red.extendField F) E) I.val
  constructor
  · rintro ⟨J,he⟩ σ hσ
    exact Subtype.ext (h.mp ⟨J.val,congrArg Subtype.val he⟩ σ hσ)
  intro hi
  obtain ⟨J,hj⟩ := h.mpr (fun σ hσ => congrArg Subtype.val (hi σ hσ))
  have hJ : J ∈ coneClosures (red.extendField F) :=
    (coneTransition_mem red E F J).mp (hj.symm ▸ I.property)
  exact ⟨⟨J,hJ⟩,Subtype.ext hj⟩

def coneOver : coneClosures (red.extendField F) ≃o
    {I : coneClosures (red.extendField E) | (coneLabels red E).field I ≤ F} :=
  isoOfRange (coneExtend red E F) _ (cone_defined_iff red E F)

theorem coneOver_apply (I : coneClosures (red.extendField F)) :
    (coneOver red E F I).val = coneExtend red E F I := rfl

theorem cone_field_of_definition (I : coneClosures (red.extendField E)) :
    ∃! J, coneExtend red E ((coneLabels red E).field I) J = I := by
  let M := (coneLabels red E).field I
  exact existsUnique_of_exists_of_unique ((cone_defined_iff red E M I).mpr le_rfl) (fun _ _ u v =>
    (coneExtend red E M).injective (u.trans v.symm))

theorem cone_degree (I : coneClosures (red.extendField E)) :
    Module.finrank K ((coneLabels red E).field I) = Nat.card ((coneLabels red E).orbit I) :=
  LabelAction.field_degree _ I

theorem group_defined_iff (I : involutionClosures (red.extendField E)) :
    (∃ J, groupExtend red E F J = I) ↔ (groupLabels red E).field I ≤ F := by
  rw [LabelAction.field_le_iff]
  have h := relative_descent (groupModel red E) F (groupModel red F) (groupModel (red.extendField F) E) I.val
  constructor
  · rintro ⟨J,he⟩ σ hσ
    exact Subtype.ext (h.mp ⟨J.val,congrArg Subtype.val he⟩ σ hσ)
  intro hi
  obtain ⟨J,hj⟩ := h.mpr (fun σ hσ => congrArg Subtype.val (hi σ hσ))
  have hJ : J ∈ involutionClosures (red.extendField F) :=
    (groupTransition_mem red E F J).mp (hj.symm ▸ I.property)
  exact ⟨⟨J,hJ⟩,Subtype.ext hj⟩

def groupOver : involutionClosures (red.extendField F) ≃o
    {I : involutionClosures (red.extendField E) | (groupLabels red E).field I ≤ F} :=
  isoOfRange (groupExtend red E F) _ (group_defined_iff red E F)

theorem groupOver_apply (I : involutionClosures (red.extendField F)) :
    (groupOver red E F I).val = groupExtend red E F I := rfl

theorem group_field_of_definition (I : involutionClosures (red.extendField E)) :
    ∃! J, groupExtend red E ((groupLabels red E).field I) J = I := by
  let M := (groupLabels red E).field I
  exact existsUnique_of_exists_of_unique ((group_defined_iff red E M I).mpr le_rfl) (fun _ _ u v =>
    (groupExtend red E M).injective (u.trans v.symm))

theorem group_degree (I : involutionClosures (red.extendField E)) :
    Module.finrank K ((groupLabels red E).field I) = Nat.card ((groupLabels red E).orbit I) :=
  LabelAction.field_degree _ I

end
end PhaseTwo.OrbitFieldLabels
