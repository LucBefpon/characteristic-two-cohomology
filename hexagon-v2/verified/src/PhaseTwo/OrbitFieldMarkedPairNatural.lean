import PhaseTwo.OrbitFieldMarkedPairOrderIndex

/-! Label indices commute with arbitrary scalar extension and all labels have rational witnesses. -/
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
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
    (h : SplitField.Marked G L)

theorem cone_index_extend (u : Null G) :
    (coneIndex red E h (extendNull red E u)).val = coneIdealAt red u :=
  congrArg Subtype.val ((coneIndex_iff red E h _ ⟨_,cone_point red _⟩).mpr (cone_map red u).symm)

theorem group_index_extend (v : Invol G) :
    ((order red).symm (groupIndex red E h (extendGroup E v))).val = groupIdealAt red v := by
  let j : involutionClosures red := ⟨_,group_point red (involutionEval v.val v.property)⟩
  have he := (groupIndex_iff red E h (extendGroup E v) (order red j)).mpr (by
    rw [OrderIso.symm_apply_apply]
    exact (group_map red v).symm)
  rw [he,OrderIso.symm_apply_apply]

theorem cone_index_onto : Function.Surjective (coneIndex red E h) := by
  obtain ⟨r⟩ := representatives red h
  exact fun i => ⟨extendNull red E (r.point i),
    Subtype.ext ((cone_index_extend red E h _).trans (r.cone i))⟩

theorem group_index_onto : Function.Surjective (groupIndex red E h) := by
  obtain ⟨r⟩ := representatives red h
  exact fun i => ⟨extendGroup E (r.partner i),(order red).symm.injective
    (Subtype.ext ((group_index_extend red E h _).trans (r.group i)))⟩

variable (D : Type) [Field D] [Algebra E D] [CharP D 2]
    {T : Type} [Field T] [Algebra E T] [CharP T 2] [IsAlgClosed T]
    (h' : SplitField.Marked (G.extendField E) T)

theorem cone_index_tower (u : Null (G.extendField E)) :
    coneIndex (red.extendField E) D h' (extendNull (red.extendField E) D u) =
      coneBase red E (coneIndex red E h u) :=
  Subtype.ext ((cone_index_extend _ _ _ _).trans ((coneIndex_iff red E h u _).mp rfl))

theorem group_index_tower (u : Invol (G.extendField E)) :
    groupIndex (red.extendField E) D h' (extendGroup D u) =
      coneBase red E (groupIndex red E h u) := by
  apply (order (red.extendField E)).symm.injective
  rw [inverse_base]
  exact Subtype.ext ((group_index_extend _ _ _ _).trans ((groupIndex_iff red E h u _).mp rfl))

end
end PhaseTwo.OrbitFieldMarkedPair
