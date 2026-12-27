import SpinSmallControl
import SpinSmallDimension

/-!
# Finite fppf central isogenies in dimensions three, four and five
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅ cover₃ cover₄ cover₅)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] tensor_finiteType Sp.finite
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {r : ℕ}

theorem three_comparison : Comparison (Sp.reductive K 1) (cover₃ K) :=
  comparison _ _ (control_three K) (odd_bound K 1)

theorem four_comparison : Comparison (redFour K) (cover₄ K) :=
  comparison _ _ (control_four K) (four_bound K)

theorem five_comparison : Comparison (Sp.reductive K 2) (cover₅ K) :=
  comparison _ _ (control_five K) (odd_bound K 2)

theorem small_fppf :
    Fppf (projection (Sp.reductive K 1) (cover₃ K)).pull.toRingHom ∧
    Fppf (projection (redFour K) (cover₄ K)).pull.toRingHom ∧
    Fppf (projection (Sp.reductive K 2) (cover₅ K)).pull.toRingHom :=
  ⟨(three_comparison K).fppf,(four_comparison K).fppf,(five_comparison K).fppf⟩

theorem small_preimages (hr : 1 ≤ r) (hu : r ≤ 2) :
    Small.Result (Sp.reductive K 1) (projectedIdeal (projection (Sp.reductive K 1) (cover₃ K)) 1) ∧
    Small.Result (redFour K) (projectedIdeal (projection (redFour K) (cover₄ K)) 2) ∧
    Small.Result (Sp.reductive K 2) (projectedIdeal (projection (Sp.reductive K 2) (cover₅ K)) r) := by
  rw [projectedIdeal_eq,projectedIdeal_eq,projectedIdeal_eq]
  exact ⟨Small.preimage_three K,Small.preimage_four K,Small.preimage_five K hr hu⟩

#print axioms three_comparison
#print axioms four_comparison
#print axioms five_comparison
#print axioms small_fppf
#print axioms small_preimages

end
end PhaseTwo.ManuscriptLate.SpinComparison
