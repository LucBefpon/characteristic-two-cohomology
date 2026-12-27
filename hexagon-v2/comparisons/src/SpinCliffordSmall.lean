import SpinCliffordVector
import SpinSmallSource

/-!
# Identifying the actual symmetric, tensor and primitive alternating sources with Clifford Spin
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup

open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅ cover₃ cover₄ cover₅)
open PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (symplectic_source product_source)
open DerivedCover
attribute [local instance] Sp.finite tensor_finiteType
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

theorem three_clifford : Nonempty (Identification (axis_three K)) :=
  identify (split_three K) _ (by decide) (symplectic_source K 1).2

theorem four_clifford : Nonempty (Identification (axis_four K)) :=
  identify (split_four K) _ (by decide) (product_source K).2

theorem five_clifford : Nonempty (Identification (axis_five K)) :=
  identify (split_five K) _ (by decide) (symplectic_source K 2).2

theorem three_cover : SchemeCover (projection (Sp.reductive K 1) (cover₃ K)) :=
  ⟨Sp.reductive K 1,(split_three K).cover,(symplectic_source K 1).2⟩

theorem four_cover : SchemeCover (projection (redFour K) (cover₄ K)) :=
  ⟨redFour K,(split_four K).cover,(product_source K).2⟩

theorem five_cover : SchemeCover (projection (Sp.reductive K 2) (cover₅ K)) :=
  ⟨Sp.reductive K 2,(split_five K).cover,(symplectic_source K 2).2⟩

#print axioms three_clifford
#print axioms four_clifford
#print axioms five_clifford
#print axioms three_cover
#print axioms four_cover
#print axioms five_cover

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
