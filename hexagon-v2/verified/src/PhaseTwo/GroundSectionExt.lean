import PhaseTwo.GroundSectionDescent
import PhaseTwo.FrobeniusActionActionsField
import CharTwo.Main

/-! # Section algebra of the relative height graded ring of Ext over K -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L]
variable [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} {d : F.Data}
open CohomologyHeight HeightGraded HeightField FrobeniusAction
variable [Algebra.FiniteType K A] (red : G.Reductive) (d : F.Data)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}

def ext_geometric :
    UpperField.Geometric (extActions red).grTwist (extActions (red.extendField L)).gr
      (H_base red L).theta :=
  UpperField.geometric red.smooth (H_base red L).extends_theta
    (FrobeniusAction.compatible red.smooth (H_base red L) (G.scalarExt_coaction L)
      (extActions red) (extActions (red.extendField L))).grTwist
    (extActions (red.extendField L)).grFactor

theorem ext (hs : UpperField.Matches F σ) :
    Nonempty (Isomorphism d (extActions red).grTwist (H red).grade (Hdegree red)) := by
  obtain ⟨p⟩ := ext_presentation (red.extendField L) d
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  exact descend red.smooth (H_base red L) p (r.sectionData hr (red.extendField L))
    (ext_geometric (L := L) red) (Hdegree_base red L) hs

end
end PhaseTwo.GroundSection
