import PhaseTwo.Descent
import PhaseTwo.Rigid

/-!
# Unique splitting over every characteristic-two field

The algebraic closure is used internally for infinitesimal rigidity and
existence. Neither a rational orbit witness nor any separability condition
on the base field is required. Uniqueness gives functoriality under
all field extensions, including purely inseparable ones.
-/

namespace PhaseTwo
open CharTwo CharTwo.AffineGroup CharTwo.Extension.ConstantRees
open CharTwo.Extension.Splitting CharTwo.Extension.Rigidity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem theoremA_splitting (red : G.Reductive) :
    ∃! φ : G.FirstExt ≃ₐ[K] G.T, IsSplitting G red φ :=
  splitting_of_geometric_rigidity red
    (positive_equivariant_derivation_zero (red.extendField (AlgebraicClosure K)))

def splitting (red : G.Reductive) : G.FirstExt ≃ₐ[K] G.T :=
  (theoremA_splitting red).choose

theorem splitting_spec (red : G.Reductive) : IsSplitting G red (splitting red) :=
  (theoremA_splitting red).choose_spec.1

theorem splitting_perfect (red : G.Reductive) [PerfectField K] :
    splitting red = canonicalSplittingPerfect red :=
  IsSplitting.unique red (splitting_spec red) (canonicalSplittingPerfect_spec red)

theorem splitting_closed (red : G.Reductive) [IsAlgClosed K] :
    splitting red = canonicalSplittingAlgClosed red :=
  IsSplitting.unique red (splitting_spec red) (canonicalSplittingAlgClosed_spec red)

theorem splitting_field (red : G.Reductive) (E : Type) [Field E] [Algebra K E] [CharP E 2] :
    extendSplitting E (splitting red) = splitting (red.extendField E) :=
  IsSplitting.unique (red.extendField E) ((splitting_spec red).baseChange E)
    (splitting_spec (red.extendField E))

theorem splitting_scalar (red : G.Reductive) (E : Type) [Field E] [Algebra K E] [CharP E 2]
    (x : G.FirstExt) :
    splitting (red.extendField E) (G.scalarExt E x) = G.scalarT E (splitting red x) := by
  rw [← splitting_field red E, extendSplitting_scalar]

/-- The same splitting trivializes the extended Rees family over the original field. -/
def constantRees (red : G.Reductive) :
    letI := polyExtAlgebra G
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  (splitting_spec red).constantReesEquiv

end
end PhaseTwo
