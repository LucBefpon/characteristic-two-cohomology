import PhaseTwo.OrbitFieldSplitDescent
import PhaseTwo.SquarePairField
import CharTwo.GeoBase

/-! # A common operator on cohomology descends both compatible splittings -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Evaluation of Ext on the involution side using Theorem A. -/
def involution (red : G.Reductive) :
    G.FirstExt ≃ₐ[K] (G.involutionAction red.smooth).lieInvariants :=
  (splitting red).trans (groupEvalLie red)

theorem common [IsAlgClosed K] (red : G.Reductive) :
    ∃ U : G.FirstExt →+ G.FirstExt, ∃ S T,
      RestrictionSplitting (G.coneAction red.smooth) S ∧
      RestrictionSplitting (G.involutionAction red.smooth) T ∧
      (∀ x, S (coneEvalLie red x) = coneEvalLie red (U x)) ∧
      (∀ x, T (involution red x) = involution red (U x)) := by
  obtain ⟨S,T,hS,hT,h⟩ := PhaseTwo.theoremC_splitting red
  refine ⟨via (coneEvalLie red).symm S,S,T,hS,hT,?_,h⟩
  intro x
  exact ((coneEvalLie red).apply_symm_apply (S (coneEvalLie red x))).symm

variable (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]

/-- The coefficient can be chosen freely, provided that it takes 1 to 1.
Both sides use the very same endomorphism of the ground cohomology. -/
theorem common_ground (red : G.Reductive) {u : L →ₗ[K] K} (hu : u 1 = 1) :
    ∃ U : G.FirstExt →+ G.FirstExt,
      Simultaneous (G.coneAction red.smooth) (G.scalarCone L red.smooth)
        ((G.extendField L).coneAction (red.extendField L).smooth) (via (coneEvalLie red) U) ∧
      Simultaneous (G.involutionAction red.smooth) (G.scalarI L)
        ((G.extendField L).involutionAction (red.extendField L).smooth) (via (involution red) U) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨V,_,_,hS,hT,e,f⟩ := common (red.extendField L)
  have hr := Smooth.reduced (G := G.extendField L) (red.extendField L).smooth
  refine ⟨descend (G.scalarExt_extends L) u V,?_,?_⟩
  · exact of_coefficient (G.scalarExt_extends L) hu (G.scalarCone_extends L red.smooth)
      (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) hr
      (coneEvalLie red) (coneEvalLie (red.extendField L))
      (fun x => (SquarePair.cone_field red L x).symm) hS e
  exact of_coefficient (G.scalarExt_extends L) hu (G.scalarI_extends L)
    (G.scalarI_point L red.smooth) hr
    (involution red) (involution (red.extendField L))
    (fun x => (SquarePair.group_field red L x).symm) hT f
end
end PhaseTwo.OrbitFieldSplit
