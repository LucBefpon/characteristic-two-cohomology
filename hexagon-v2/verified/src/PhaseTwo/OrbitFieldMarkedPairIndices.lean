import PhaseTwo.OrbitFieldMarkedPairScalar

/-! Orbit labels of arbitrary rational points over all field extensions. -/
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
variable (E : Type) [Field E] [Algebra K E] [CharP E 2] (h : SplitField.Marked G L)

def coneIndex (h : SplitField.Marked G L) (u : Null (G.extendField E)) : coneClosures red :=
  (coneEquiv red E h).symm ⟨coneIdealAt (red.extendField E) u,cone_point (red.extendField E) _⟩

def groupIndex (h : SplitField.Marked G L) (v : Invol (G.extendField E)) : coneClosures red :=
  order red ((groupEquiv red E h).symm
    ⟨groupIdealAt (red.extendField E) v,group_point (red.extendField E) _⟩)

theorem coneIndex_iff (u : Null (G.extendField E)) (i : coneClosures red) :
    coneIndex red E h u = i ↔
      coneIdealAt (red.extendField E) u = i.val.map (G.scalarCone E red.smooth) := by
  rw [coneIndex,OrderIso.symm_apply_eq]
  exact Subtype.ext_iff

theorem groupIndex_iff (v : Invol (G.extendField E)) (i : coneClosures red) :
    groupIndex red E h v = i ↔
      groupIdealAt (red.extendField E) v = ((order red).symm i).val.map (G.scalarI E) := by
  rw [groupIndex,← OrderIso.eq_symm_apply,OrderIso.symm_apply_eq]
  exact Subtype.ext_iff

theorem same_index (u : Null (G.extendField E)) (v : Invol (G.extendField E)) :
    groupIndex red E h v = coneIndex red E h u ↔ Match (red.extendField E) u v := by
  have hi := (coneIndex_iff red E h u _).mp rfl
  have he := inverse_extension E red (coneIndex red E h u)
  rw [groupIndex_iff,← he,order_symm,Match,hi]
  exact eq_comm

theorem paired_index {u : Null (G.extendField E)} {v : Invol (G.extendField E)}
    (huv : Pair (red.extendField E) u v) :
    groupIndex red E h v = coneIndex red E h u :=
  (same_index red E h u v).mpr (pair_matches _ huv)

end
end PhaseTwo.OrbitFieldMarkedPair
