import CharTwo.TowerSymbols
import CharTwo.DerivedBaseChange

/-!
# Coherence at all five algebras of Theorem A

Use the symbol isomorphism to compare the two pullbacks of derived
extensions, and then the two evaluation isomorphisms for the invariant
algebras. All these arrows are the original scalar extension maps.
-/
namespace CharTwo.AffineGroup
noncomputable section
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

set_option maxHeartbeats 1200000
namespace Reductive
variable {G} [Algebra.FiniteType K A] [CharP K 2] [CharP L 2] [CharP M 2] (h : G.Reductive)

include h in
theorem tower_ext (x : G.FirstExt) :
    (G.towerIso L M).cohomology ((G.extendField L).scalarExt M (G.scalarExt L x)) =
      G.scalarExt M x := by
  obtain ⟨z,rfl⟩ := h.extSymbol.surjective x
  rw [← h.scalarExt_symbol L,← (h.extendField L).scalarExt_symbol M,← h.scalarExt_symbol M]
  let i := G.towerIso L M
  let e := i.change (h.extendField M) ((h.extendField L).extendField M)
    (h.extendField M).maps ((h.extendField L).extendField M).maps
  exact (e.symbol ((G.extendField L).scalarGrT M (G.scalarGrT L z))).symm.trans
    (congrArg (h.extendField M).extSymbol (G.tower_graded L M z))

theorem tower_coneFirst (x : (G.coneAction h.smooth).firstInvariants) :
    (G.towerIso L M).cone (h.extendField M).smooth ((h.extendField L).extendField M).smooth
      ((h.extendField L).scalarConeFirst M (h.scalarConeFirst L x)) = h.scalarConeFirst M x := by
  obtain ⟨y,rfl⟩ := h.extEvaluation.surjective x
  rw [← h.scalarExt_eval L,← (h.extendField L).scalarExt_eval M,← h.scalarExt_eval M]
  let e := (G.towerIso L M).change (h.extendField M) ((h.extendField L).extendField M)
    (h.extendField M).maps ((h.extendField L).extendField M).maps
  exact (e.cup ((G.extendField L).scalarExt M (G.scalarExt L y))).symm.trans
    (congrArg (h.extendField M).extEvaluation (h.tower_ext L M y))

theorem tower_involutionFirst (x : (G.involutionAction h.smooth).firstInvariants) :
    (G.towerIso L M).involution (h.extendField M).smooth ((h.extendField L).extendField M).smooth
      ((h.extendField L).scalarIFirst M (h.scalarIFirst L x)) = h.scalarIFirst M x := by
  obtain ⟨y,rfl⟩ := ((theoremAFields K).at_group G h).tate.bijective.2 x
  rw [← h.scalarIFirst_eval L,← (h.extendField L).scalarIFirst_eval M,← h.scalarIFirst_eval M]
  let e := (G.towerIso L M).change (h.extendField M) ((h.extendField L).extendField M)
    (h.extendField M).maps ((h.extendField L).extendField M).maps
  exact (e.tate ((G.extendField L).scalarT M (G.scalarT L y))).symm.trans
    (congrArg (h.extendField M).tateEvaluation (G.tower_tate L M y))

end Reductive
end
end CharTwo.AffineGroup
