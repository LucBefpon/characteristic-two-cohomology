import PhaseTwo.OrbitFieldLabelsTransfer

/-! Canonical models for the two representations, and the orbit condition in any closed overfield. -/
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

theorem coneModel : Scalar.Extends K L (G.scalarCone L red.smooth) := by
  let := (Geometric.reductions (R := L) red).1
  exact G.scalarCone_extends L red.smooth

include red in
omit [CharP L 2] in
theorem groupModel : Scalar.Extends K L (G.scalarI L) := by
  let := (Geometric.reductions (R := L) red).2
  exact G.scalarI_extends L

theorem coneCompatible : FieldTest.Compatible (coneModel red L)
    (G.coneAction red.smooth) ((G.extendField L).coneAction (red.extendField L).smooth) := by
  let := (Geometric.reductions (R := L) red).1
  exact fun _ _ _ _ _ => G.scalarCone_point L red.smooth

theorem groupCompatible : FieldTest.Compatible (groupModel red L)
    (G.involutionAction red.smooth) ((G.extendField L).involutionAction (red.extendField L).smooth) := by
  let := (Geometric.reductions (R := L) red).2
  exact G.scalarI_point L red.smooth

variable (E : Type) [Field E] [Algebra K E] [CharP E 2] [Algebra E L] [IsScalarTower K E L]

def coneTransition : (G.extendField E).Cone →+* (G.extendField L).Cone :=
  transition (coneModel red L) (coneModel red E) (coneModel (red.extendField E) L)

def groupTransition : (G.extendField E).Involutions →+* (G.extendField L).Involutions :=
  transition (groupModel red L) (groupModel red E) (groupModel (red.extendField E) L)

theorem coneTransition_extends : Scalar.Extends E L (coneTransition red L E) :=
  transition_extends (coneModel red L) (coneModel red E) (coneModel (red.extendField E) L)

omit [CharP L 2] in
theorem groupTransition_extends : Scalar.Extends E L (groupTransition red L E) :=
  transition_extends (groupModel red L) (groupModel red E) (groupModel (red.extendField E) L)

theorem cone_geometric [IsAlgClosed L] (I : Ideal (G.extendField E).Cone) :
    IsGeometric (coneTransition red L E) ((G.extendField L).coneAction (red.extendField L).smooth) I
      ↔ I ∈ coneClosures (red.extendField E) := by
  rw [coneTransition,transfer_geometric _ _ _ (coneCompatible red L) (coneCompatible red E)
    (coneCompatible (red.extendField E) L), geometric_cone L (red.extendField E), cone_mem_iff L]

theorem group_geometric [IsAlgClosed L] (I : Ideal (G.extendField E).Involutions) :
    IsGeometric (groupTransition red L E)
      ((G.extendField L).involutionAction (red.extendField L).smooth) I
      ↔ I ∈ involutionClosures (red.extendField E) := by
  rw [groupTransition,transfer_geometric _ _ _ (groupCompatible red L) (groupCompatible red E)
    (groupCompatible (red.extendField E) L), geometric_group L (red.extendField E), group_mem_iff L]

end
end PhaseTwo.OrbitFieldLabels
