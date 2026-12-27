import PhaseTwo.OrbitFieldSplitCommon
import PhaseTwo.OrbitFieldSplitRational

/-! # Theorem C, compatible Frobenius splittings over arbitrary fields -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Simultaneous splitting for every K-defined geometric orbit closure and
every rational orbit, on both Lie invariant rings, compatible with Theorem A.
The geometric field can be the algebraic closure or a larger extension. -/
theorem theoremC_splitting (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) :
    ∃ S T, Simultaneous (G.coneAction red.smooth) (G.scalarCone L red.smooth)
        ((G.extendField L).coneAction (red.extendField L).smooth) S ∧
      Simultaneous (G.involutionAction red.smooth) (G.scalarI L)
        ((G.extendField L).involutionAction (red.extendField L).smooth) T ∧
      ∀ x : G.FirstExt, T (groupEvalLie red (splitting red x)) =
        groupEvalLie red (splitting red ((coneEvalLie red).symm (S (coneEvalLie red x)))) := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  obtain ⟨U,hS,hT⟩ := common_ground L red hu
  refine ⟨_,_,hS,hT,fun x => ?_⟩
  change via (involution red) U (involution red x) =
    involution red ((coneEvalLie red).symm (via (coneEvalLie red) U (coneEvalLie red x)))
  rw [via_apply,via_apply,AlgEquiv.symm_apply_apply]
end
end PhaseTwo.OrbitFieldSplit
