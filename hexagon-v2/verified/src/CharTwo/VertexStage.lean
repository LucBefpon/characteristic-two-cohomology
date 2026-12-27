import CharTwo.VertexStageStatement
import CharTwo.SymbolCanonicalShift
import CharTwo.SymbolCanonicalInternal

/-!
# Theorem B and the rational action at every ordinary Ext stage

For the normalized cup and derived self-Ext rings, respectively, the
scheme action on each graded canonical piece agrees with the one
computed by the finite stages of local cohomology. The finite-stage
construction of these actions is independent of the fixed generator.
See VertexStageNotes.md for the proof dependencies and distinction
between the two uses of Ext.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Canonical
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

theorem stage_cup (red : G.Reductive) :
    Stage.Verified G.cupInternal G.cupAction_graded d.D := by
  let := (d.both red).1.cohomology_ring.gorenstein.1
  exact Stage.verified G.cupInternal (G.separating_of_smooth red.smooth)
    G.cup_part_finite (d.both red).2.canonical

theorem stage_ext (red : G.Reductive) :
    Stage.Verified G.extInternal G.extAction_graded d.D := by
  let := ((d.both red).1.cohomology_ring.transfer G.barExt).gorenstein.1
  exact Stage.verified G.extInternal (G.separating_of_smooth red.smooth)
    G.ext_part_finite (d.derived_shift red)

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.Canonical.Stage.Family.ext_orbit
#print axioms CharTwo.Canonical.Stage.tower
#print axioms CharTwo.Canonical.Stage.Tower.scalar_test
#print axioms CharTwo.Canonical.Stage.diagram
#print axioms CharTwo.Canonical.Stage.Tower.limit_exists
#print axioms CharTwo.Canonical.Stage.baseEquiv
#print axioms CharTwo.Canonical.Stage.contra_test
#print axioms CharTwo.Canonical.Stage.duality
#print axioms CharTwo.Canonical.Stage.verified
#print axioms CharTwo.AffineGroup.Flag.Data.stage_cup
#print axioms CharTwo.AffineGroup.Flag.Data.stage_ext
