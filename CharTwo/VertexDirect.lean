import CharTwo.VertexDirectStatement
import CharTwo.SymbolCanonicalRational
import CharTwo.SymbolCanonicalShift

/-!
# Direct limits of Ext and the final clause of Theorem B

The colimit computation applies to both rings used for first-kernel
self-Ext. In cohomological degree D it identifies the canonical module
in degree j with compatible functionals on the internal degree -j Ext
groups. The multiplication and group action on these functionals are
computed stage by stage. A rational generator has degree D and is fixed
on every commutative test algebra.

See `VertexDirectNotes.md` for the dependencies and the convention
distinguishing the power of the ideal from the cohomological degree.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Canonical
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem direct_cup_iff (G : AffineGroup K A) (D : ℕ) :
    Direct.Shift G.cupAction_graded D D ↔ G.CanonicalShift D :=
  Direct.shift_iff G.cupAction_graded D D

theorem direct_ext_iff (G : AffineGroup K A) (D : ℕ) :
    Direct.Shift G.extAction_graded D D ↔ G.ExtCanonicalShift D :=
  Direct.shift_iff G.extAction_graded D D

namespace Flag.Data
variable [IsAlgClosed K] {F : G.Flag} (d : F.Data)

theorem direct_cup (red : G.Reductive) :
    Direct.Computation G.cupInternal G.cupAction_graded ∧
    Direct.Shift G.cupAction_graded d.D d.D ∧
    Direct.RationalShift G.cupAction_graded d.D d.D := by
  let := (d.both red).1.cohomology_ring.gorenstein.1
  have hw := (d.both red).2.canonical
  have hr : G.cupAction_graded.FixedGenerator d.D d.D := hw
  exact ⟨Direct.computation _ _,(G.direct_cup_iff _).mpr hw,
    Direct.rational_shift (hr.scheme G.cup_part_finite (G.cup_part_stable red.smooth)
      (G.separating_of_smooth red.smooth))⟩

theorem direct_ext (red : G.Reductive) :
    Direct.Computation G.extInternal G.extAction_graded ∧
    Direct.Shift G.extAction_graded d.D d.D ∧
    Direct.RationalShift G.extAction_graded d.D d.D := by
  let := ((d.both red).1.cohomology_ring.transfer G.barExt).gorenstein.1
  have hw := d.derived_shift red
  exact ⟨Direct.computation _ _,(G.direct_ext_iff _).mpr hw,
    Direct.rational_shift (hw.scheme red.smooth)⟩

end Flag.Data
end
end CharTwo.AffineGroup

#print axioms CharTwo.Canonical.Direct.value_bijective
#print axioms CharTwo.Canonical.Direct.inclusion_zeroth
#print axioms CharTwo.Canonical.Direct.isColimit
#print axioms CharTwo.Canonical.Direct.internal_ext
#print axioms CharTwo.Canonical.Direct.degreeColimit
#print axioms CharTwo.Canonical.Direct.computation
#print axioms CharTwo.Canonical.Direct.dualEquiv
#print axioms CharTwo.Canonical.Direct.rational_shift
#print axioms CharTwo.AffineGroup.Flag.Data.direct_cup
#print axioms CharTwo.AffineGroup.Flag.Data.direct_ext
