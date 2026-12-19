import CharTwo.BarFunctorAudit
import CharTwo.BarFunctorRestriction

/-!
# Independent check on the invariant extensions used by the comparison

The restricted maps constructed by testing first-kernel fixed functions
are the actual maps occurring in the tensor comparison. The extension
property follows directly from coefficient extraction.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (L : Type) [Field L] [Algebra K L] [CharP L 2] (h : G.Reductive)

theorem invariant_extensions : Scalar.Extends K L (h.scalarConeFirst L) ∧
    Scalar.Extends K L (h.scalarIFirst L) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) h
  exact ⟨coneFirst_extends G L h.smooth,involutionFirst_extends G L h.smooth⟩

end
end CharTwo.BarFunctor

#print axioms CharTwo.BarFunctor.first_iff
#print axioms CharTwo.BarFunctor.part_first
#print axioms CharTwo.BarFunctor.first_extends
#print axioms CharTwo.BarFunctor.coneFirst_extends
#print axioms CharTwo.BarFunctor.involutionFirst_extends
#print axioms CharTwo.BarFunctor.invariant_extensions
