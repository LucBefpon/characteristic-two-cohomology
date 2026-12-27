import PhaseTwo.OrbitFieldLabelsModels
import PhaseTwo.OrbitFieldLabelsComposition

/-! Recognition of geometric labels after an arbitrary extension in the direct models. -/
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
variable (F : Type) [Field F] [Algebra K F] [CharP F 2] [Algebra F E] [IsScalarTower K F E]
variable (L : Type) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [Algebra F L] [IsScalarTower K F L] [IsScalarTower F E L] [CharP L 2]

theorem coneTransition_comp :
    (coneTransition red L E).comp (coneTransition red E F) = coneTransition red L F :=
  transition_comp (coneModel red L) (coneModel red F) (coneModel (red.extendField F) L)
    (coneModel red E) (coneModel (red.extendField F) E) (coneModel (red.extendField E) L)

theorem coneTransition_mem (I : Ideal (G.extendField F).Cone) :
    I.map (coneTransition red E F) ∈ coneClosures (red.extendField E) ↔
      I ∈ coneClosures (red.extendField F) := by
  let M := AlgebraicClosure E
  let := Algebra.compHom M (algebraMap K E)
  let := IsScalarTower.of_compHom K E M
  let := Algebra.compHom M (algebraMap F E)
  let := IsScalarTower.of_compHom F E M
  have hm : ∀ x : K, algebraMap K M x = algebraMap F M (algebraMap K F x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply K E M,IsScalarTower.algebraMap_apply F E M,
      ← IsScalarTower.algebraMap_apply K F E]
  let := IsScalarTower.of_algebraMap_eq hm
  rw [← cone_geometric red M E, ← cone_geometric red M F]
  unfold IsGeometric
  simp only [Ideal.map_map,coneTransition_comp]

omit [CharP L 2] in
theorem groupTransition_comp :
    (groupTransition red L E).comp (groupTransition red E F) = groupTransition red L F :=
  transition_comp (groupModel red L) (groupModel red F) (groupModel (red.extendField F) L)
    (groupModel red E) (groupModel (red.extendField F) E) (groupModel (red.extendField E) L)

theorem groupTransition_mem (I : Ideal (G.extendField F).Involutions) :
    I.map (groupTransition red E F) ∈ involutionClosures (red.extendField E) ↔
      I ∈ involutionClosures (red.extendField F) := by
  let M := AlgebraicClosure E
  let := Algebra.compHom M (algebraMap K E)
  let := IsScalarTower.of_compHom K E M
  let := Algebra.compHom M (algebraMap F E)
  let := IsScalarTower.of_compHom F E M
  have hm : ∀ x : K, algebraMap K M x = algebraMap F M (algebraMap K F x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply K E M,IsScalarTower.algebraMap_apply F E M,
      ← IsScalarTower.algebraMap_apply K F E]
  let := IsScalarTower.of_algebraMap_eq hm
  rw [← group_geometric red M E, ← group_geometric red M F]
  unfold IsGeometric
  simp only [Ideal.map_map,groupTransition_comp]

end
end PhaseTwo.OrbitFieldLabels
