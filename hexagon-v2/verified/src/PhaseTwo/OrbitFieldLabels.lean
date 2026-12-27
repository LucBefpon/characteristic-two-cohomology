import PhaseTwo.OrbitFieldLabelsCriterion
import PhaseTwo.OrbitFieldLabelsField

/-! # Galois descent and the fields of definition of the paired geometric closures -/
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
variable [IsAlgClosed L]

omit [IsAlgClosed L] in
theorem cone_unique (F : IntermediateField K L) (I : coneClosures (red.extendField L)) :
    (∃! J, coneExtend red L F J = I) ↔ ∃ J, coneExtend red L F J = I :=
  ⟨ExistsUnique.exists,fun h => existsUnique_of_exists_of_unique h
    (fun _ _ u v => (coneExtend red L F).injective (u.trans v.symm))⟩

theorem cone_field (I : coneClosures (red.extendField L)) :
    (coneLabels red L).FieldOfDefinition I (fun F => ∃! J, coneExtend red L F J = I) := by
  let := finite_cone (red.extendField L)
  have h := cone_closed_degree red L I
  obtain ⟨hf,hs⟩ := LabelAction.finite_separable _ I h
  exact ⟨hf,hs,h,fun F => (cone_unique red L F I).trans (cone_closed_iff red L F I),
    fun F => (cone_unique red L F I).trans (cone_closed_over red L F I)⟩

omit [IsAlgClosed L] in
theorem group_unique (F : IntermediateField K L) (I : involutionClosures (red.extendField L)) :
    (∃! J, groupExtend red L F J = I) ↔ ∃ J, groupExtend red L F J = I :=
  ⟨ExistsUnique.exists,fun h => existsUnique_of_exists_of_unique h
    (fun _ _ u v => (groupExtend red L F).injective (u.trans v.symm))⟩

theorem group_field (I : involutionClosures (red.extendField L)) :
    (groupLabels red L).FieldOfDefinition I (fun F => ∃! J, groupExtend red L F J = I) := by
  let := finite_group (red.extendField L)
  have h := group_closed_degree red L I
  obtain ⟨hf,hs⟩ := LabelAction.finite_separable _ I h
  exact ⟨hf,hs,h,fun F => (group_unique red L F I).trans (group_closed_iff red L F I),
    fun F => (group_unique red L F I).trans (group_closed_over red L F I)⟩

/-- For every closed comparison field, both ground posets are the fixed subposets.
Their comparison is equivariant and the fields of matched labels coincide.
The degree in each field certificate counts the automorphic conjugates. -/
theorem theoremC_labels :
    (∃ (e : coneClosures red ≃o (coneLabels red L).fixed)
       (f : involutionClosures red ≃o (groupLabels red L).fixed),
      (∀ I, (e I).val = coneBase red L I) ∧
      (∀ J, (f J).val = groupBase red L J) ∧
      (∀ J, order (red.extendField L) (f J).val = (e (order red J)).val)) ∧
    (∀ σ J, order (red.extendField L) ((groupLabels red L).move σ J) =
      (coneLabels red L).move σ (order (red.extendField L) J)) ∧
    (∀ I, (coneLabels red L).FieldOfDefinition I (fun F => ∃! J, coneExtend red L F J = I)) ∧
    (∀ J, (groupLabels red L).FieldOfDefinition J (fun F => ∃! I, groupExtend red L F I = J)) ∧
    (∀ J, (coneLabels red L).separable (order (red.extendField L) J) =
      (groupLabels red L).separable J) :=
  ⟨⟨coneClosed red L,groupClosed red L,coneClosed_apply red L,groupClosed_apply red L,
    order_closed red L⟩,order_move red L,cone_field red L,group_field red L,order_separable red L⟩

end
end PhaseTwo.OrbitFieldLabels
