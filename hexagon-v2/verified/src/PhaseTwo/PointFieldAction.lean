import PhaseTwo.PointFieldMinimal
import PhaseTwo.SquarePairAction

/-! # The minimal extensions are constant on rational orbits -/
namespace PhaseTwo.PointField
noncomputable section
open CharTwo CharTwo.AffineGroup SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {F : Type} [Field F] [Algebra K F] [CharP F 2]

section Forward
variable (x : G.Cone →ₐ[K] F)

theorem forward_iff (E : IntermediateField F (AlgebraicClosure F))
    [Algebra K E] [IsScalarTower K F E] :
    forwardField red x ≤ E ↔ ∃! y, Paired red ((IsScalarTower.toAlgHom K F E).comp x) y :=
  (forward_minimal red x E).trans (group_exists red ((IsScalarTower.toAlgHom K F E).comp x)).symm

theorem forward_act_le (g : G.Point F) :
    forwardField red ((G.coneAction red.smooth).point x g) ≤ forwardField red x := by
  let E := forwardField red x
  let := Algebra.compHom E (algebraMap K F)
  let := IsScalarTower.of_compHom K F E
  let u := IsScalarTower.toAlgHom K F E
  obtain ⟨y,hy,_⟩ := (forward_iff red x E).mp le_rfl
  apply (forward_iff red _ E).mpr
  have e := hy.act (Point.extend u g)
  rw [← AlgebraAction.point_extend] at e
  exact ⟨_,e,fun _ h => h.right e⟩

theorem forward_act (g : G.Point F) :
    forwardField red ((G.coneAction red.smooth).point x g) = forwardField red x := by
  apply le_antisymm (forward_act_le red x g)
  have e := forward_act_le red ((G.coneAction red.smooth).point x g) g⁻¹
  rwa [← AlgebraAction.point_mul,mul_inv_cancel,AlgebraAction.point_one] at e
end Forward

section Backward
variable (x : G.Involutions →ₐ[K] F)

theorem backward_iff (E : IntermediateField F (AlgebraicClosure F))
    [Algebra K E] [IsScalarTower K F E] :
    backwardField red x ≤ E ↔ ∃! y, Paired red y ((IsScalarTower.toAlgHom K F E).comp x) :=
  (backward_minimal red x E).trans (cone_exists red ((IsScalarTower.toAlgHom K F E).comp x)).symm

theorem backward_act_le (g : G.Point F) :
    backwardField red ((G.involutionAction red.smooth).point x g) ≤ backwardField red x := by
  let E := backwardField red x
  let := Algebra.compHom E (algebraMap K F)
  let := IsScalarTower.of_compHom K F E
  let u := IsScalarTower.toAlgHom K F E
  obtain ⟨y,hy,_⟩ := (backward_iff red x E).mp le_rfl
  apply (backward_iff red _ E).mpr
  have e := hy.act (Point.extend u g)
  rw [← AlgebraAction.point_extend] at e
  exact ⟨_,e,fun _ h => h.left e⟩

theorem backward_act (g : G.Point F) :
    backwardField red ((G.involutionAction red.smooth).point x g) = backwardField red x := by
  apply le_antisymm (backward_act_le red x g)
  have e := backward_act_le red ((G.involutionAction red.smooth).point x g) g⁻¹
  rwa [← AlgebraAction.point_mul,mul_inv_cancel,AlgebraAction.point_one] at e
end Backward

end
end PhaseTwo.PointField
