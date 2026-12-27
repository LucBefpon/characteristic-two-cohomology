import PhaseTwo.OrbitFieldLabelsCompare
import PhaseTwo.OrbitFieldLabelsExtension

/-! Passing a label to a subfield of the comparison field containing its field of definition. -/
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
variable (F : IntermediateField K L)

theorem cone_ascend (i : coneClosures (red.extendField E))
    (h : ∀ b : E, algebraMap E L b ∈ F) :
    ∃ J, coneExtend red L F J = coneExtend red L E i := by
  let f : E →ₐ[K] F := (IsScalarTower.toAlgHom K E L).codRestrict F.toSubalgebra (fun b => h b)
  let : Algebra E F := f.toRingHom.toAlgebra
  let : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hL : ∀ b : E, algebraMap E L b = algebraMap F L (algebraMap E F b) := fun b => rfl
  let := IsScalarTower.of_algebraMap_eq hL
  exact ⟨coneExtend red F E i,coneExtend_comp red F E L i⟩

theorem cone_subfield [IsAlgClosed L] (I : coneClosures (red.extendField F)) :
    (coneLabels red L).separable (coneExtend red L F I) ≤ F := by
  intro x hx
  obtain ⟨y,rfl⟩ := LabelAction.separable_le _ (coneExtend red L F I)
    (LabelAction.fixes_image _ _ _ (coneExtend_move red L F) I) x hx
  exact y.property

theorem group_ascend (i : involutionClosures (red.extendField E))
    (h : ∀ b : E, algebraMap E L b ∈ F) :
    ∃ J, groupExtend red L F J = groupExtend red L E i := by
  let f : E →ₐ[K] F := (IsScalarTower.toAlgHom K E L).codRestrict F.toSubalgebra (fun b => h b)
  let : Algebra E F := f.toRingHom.toAlgebra
  let : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hL : ∀ b : E, algebraMap E L b = algebraMap F L (algebraMap E F b) := fun b => rfl
  let := IsScalarTower.of_algebraMap_eq hL
  exact ⟨groupExtend red F E i,groupExtend_comp red F E L i⟩

theorem group_subfield [IsAlgClosed L] (I : involutionClosures (red.extendField F)) :
    (groupLabels red L).separable (groupExtend red L F I) ≤ F := by
  intro x hx
  obtain ⟨y,rfl⟩ := LabelAction.separable_le _ (groupExtend red L F I)
    (LabelAction.fixes_image _ _ _ (groupExtend_move red L F) I) x hx
  exact y.property

end
end PhaseTwo.OrbitFieldLabels
