import PhaseTwo.OrbitFieldMarkedPairIndices
import PhaseTwo.OrbitFieldMarkedPairConjugate

/-! Index comparisons agree with full scheme orbit ideal comparisons over each overfield. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
variable {E : Type} [Field E] [Algebra K E] [CharP E 2]
    (h : SplitField.Marked G L)

theorem coneIndex_le (u v : Null (G.extendField E)) :
    coneIndex red E h u ≤ coneIndex red E h v ↔
      coneIdealAt (red.extendField E) u ≤ coneIdealAt (red.extendField E) v := by
  rw [coneIndex,coneIndex,OrderIso.le_iff_le]
  rfl

theorem groupIndex_le (u v : Invol (G.extendField E)) :
    groupIndex red E h u ≤ groupIndex red E h v ↔
      groupIdealAt (red.extendField E) u ≤ groupIdealAt (red.extendField E) v := by
  rw [groupIndex,groupIndex,OrderIso.le_iff_le,OrderIso.le_iff_le]
  rfl

variable (D : Type) [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]

theorem coneIndex_eq (u v : Null (G.extendField E)) :
    coneIndex red E h u = coneIndex red E h v ↔
      ∃ g, extendNull (red.extendField E) D v = tr (extendNull (red.extendField E) D u) g := by
  rw [← cone_conjugate_iff (red.extendField E),le_antisymm_iff,
    coneIndex_le,coneIndex_le,← le_antisymm_iff]

theorem groupIndex_eq (u v : Invol (G.extendField E)) :
    groupIndex red E h u = groupIndex red E h v ↔
      IsConj (extendPoint D u.val) (extendPoint D v.val) := by
  rw [← group_conjugate_iff (red.extendField E),le_antisymm_iff,
    groupIndex_le,groupIndex_le,← le_antisymm_iff]

theorem geometric_match (u : Null (G.extendField E)) (v : Invol (G.extendField E)) :
    groupIndex red E h v = coneIndex red E h u ↔
      IsConj (expPoint ((red.extendField E).extendField D)
        (extendNull (red.extendField E) D u)).val (extendPoint D v.val) :=
  (same_index red E h u v).trans (match_iff _)

end
end PhaseTwo.OrbitFieldMarkedPair
