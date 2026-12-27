import CharTwo.PerpInduction
import CharTwo.LocalLeviPlacement

/-!
# Closing the induction on perpendicular subgroups

Only the existence of the structural choices, the Lie rank bound
and the absence of doubled roots remain in this global implication.
The proof now works directly on each central form.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Flag.Data

theorem perpendicular_subgroups (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    PerpendicularSubgroups K := by
  intro A _ _ _ _ G F d p a _ rank reduced h _ L hf
  exact L.placement hf rank reduced h

namespace AffineGroup.Flag.Data.RootRank
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (rank : d.RootRank) (red : G.Reductive) (hr : d.NoDouble)
include rank red hr

theorem residual : F.T.RootBounds red.smooth d.D :=
  (PerpendicularSubgroups.by_size (perpendicular_subgroups K) d.N red rank hr rfl).1

theorem both : G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  rank.comparison red hr (rank.residual red hr)

end AffineGroup.Flag.Data.RootRank

theorem joint_of_structure (choices : RootDataExistence) (roots : RootStructure) :
    TheoremA ∧ TheoremB :=
  joint_of_placements choices roots perpendicular_subgroups

end
end CharTwo

#print axioms CharTwo.perpendicular_subgroups
#print axioms CharTwo.AffineGroup.Flag.Data.RootRank.residual
#print axioms CharTwo.AffineGroup.Flag.Data.RootRank.both
#print axioms CharTwo.joint_of_structure
